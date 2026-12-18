module

public import Connes.GyzInterface

/-!
# Trace estimates for the rectangular reduction

Consequences of the reduced interface. Names follow the Gao–Yu–Zhi trace, Markov
and projection APIs so that the game arguments can use either implementation.
-/

@[expose] public section
namespace MIPStar.Connes.MatrixSupport

open AltPort Matrix Finset
open scoped AltPort.CPCompat BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
  CStarAlgebra InnerProductSpace

variable {d h : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem rectangular_trace_gram (A : Matrix ι κ ℂ) :
    (Aᴴ * A).trace = ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [← rect_trace_gram_re]
  have e : star (Aᴴ * A).trace = (Aᴴ * A).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  exact (Complex.conj_eq_iff_re.mp e).symm

@[simp] theorem hsNorm_unitary [NeZero d] (U : UnitaryMatrix d) : hsNorm U.val = 1 := by
  simpa using hsNorm_unitary_mul U 1

theorem hsNorm_add_sq_of_gram_zero (X Y : CMatrix d) (h : star X * Y = 0) :
    hsNorm (X + Y) ^ 2 = hsNorm X ^ 2 + hsNorm Y ^ 2 := by
  have he : star Y * X = 0 := by simpa only [StarMul.star_mul, star_star, star_zero] using congrArg star h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← normalizedTrace_gram, ← normalizedTrace_gram,
    ← normalizedTrace_gram, star_add, add_mul, mul_add, mul_add, h, he,
    zero_add, add_zero, normalizedTrace_add]

theorem matrixProjection_compression_loss_sq (P X : CMatrix d) (hP : IsStarProjection P)
    (hX : matrixOpNorm X ≤ 1) :
    hsNorm (X - P * X * P) ^ 2 ≤ 2 * (normalizedTrace (1 - P)).re :=
  (Real.le_sqrt (hsNorm_nonneg _) (mul_nonneg (by norm_num)
    (Complex.nonneg_iff.mp (normalizedTrace_nonneg _ hP.one_sub.nonneg)).1)).mp (matrixProjection_compression_loss P X hP hX)

theorem matrixTraceProjection_defect_hsNorm_le [NeZero d]
    (S : StarSubalgebra ℂ (CMatrix d)) (X : CMatrix d) :
    hsNorm (X - matrixTraceProjection S X) ≤ hsNorm X := by
  rw [← finiteMatrixHilbert_norm, ← finiteMatrixHilbert_norm d X, map_sub,
    matrixTraceProjection_embedding, ← Submodule.starProjection_orthogonal_val]
  exact Submodule.norm_starProjection_apply_le _ _

theorem matrixLazyMarkov_pow_star (U : Fin h → UnitaryMatrix d) (k : Nat) (X : CMatrix d) :
    (matrixLazyMarkov U ^ k) (star X) = star ((matrixLazyMarkov U ^ k) X) :=
  MatrixKit.completelyPositiveMap_star (matrixMarkovPowerCP U k) X

theorem matrixUCP_matrixOpNorm_le (F : CMatrix d →CP CMatrix d) (hF : F 1 = 1) (X : CMatrix d) :
    matrixOpNorm (F X) ≤ matrixOpNorm X :=
  MatrixKit.completelyPositiveMap_norm_le F hF X

theorem matrix_mul_spectralCut_zero {A : CMatrix d} (hA : A.IsHermitian) :
    A * matrixSpectralCut A 0 = A⁺ := by
  rw [matrixSpectralCut, matrix_posPart_eq_cfc]
  conv_lhs => lhs; rw [← cfc_id' ℝ A hA.isSelfAdjoint]
  rw [← cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  rcases le_total 0 x with h | h
  · simp [spectralStep, h]
  rcases h.eq_or_lt with rfl | h
  · simp
  simp [spectralStep, not_le.mpr h, max_eq_right h.le]

theorem normalizedTrace_mul_le_posPart {A Q : CMatrix d}
    (hA : IsSelfAdjoint A) (hQ : 0 ≤ Q) (hQ1 : Q ≤ 1) :
    (normalizedTrace (A * Q)).re ≤ (normalizedTrace A⁺).re := by
  obtain ⟨_, _, eq, best⟩ := normalizedTrace_posPart_variational hA.isHermitian
  exact (best Q hQ hQ1).trans_eq eq

theorem normalizedTrace_posPart_mono {A B : CMatrix d} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hAB : A ≤ B) :
    (normalizedTrace A⁺).re ≤ (normalizedTrace B⁺).re := by
  obtain ⟨P, hp, eq, _⟩ := normalizedTrace_posPart_variational hA.isHermitian
  have t := normalizedTrace_mul_re_mono hp.nonneg hAB
  rw [normalizedTrace_mul_comm P A, normalizedTrace_mul_comm P B, eq] at t
  exact t.trans (normalizedTrace_mul_le_posPart hB hp.nonneg hp.le_one)

theorem matrix_projection_commutator_offDiagonal {U F : CMatrix d} (hF : F * F = F) :
    (U * F - F * U) * F + F * (U * F - F * U) = U * F - F * U := by
  rw [sub_mul, mul_sub, mul_assoc U, ← mul_assoc F F, hF, mul_assoc F U]
  abel

/-- The two off-diagonal blocks contribute equally to the real pairing. -/
theorem normalizedTrace_skew_offDiagonal_pairing {C K F : CMatrix d}
    (hF : IsSelfAdjoint F) (hC : star C = -C) (hK : star K = -K)
    (hCF : C * F + F * C = C) :
    (normalizedTrace (star C * K)).re = 2 * (normalizedTrace (star C * (K * F))).re := by
  have e : (normalizedTrace (C * F * K)).re = (normalizedTrace (C * (K * F))).re := by
    rw [← Complex.conj_re (normalizedTrace (C * F * K)), ← Complex.star_def,
      ← normalizedTrace_star, StarMul.star_mul, StarMul.star_mul, hF.star_eq, hK, hC,
      mul_neg, neg_mul_neg, ← mul_assoc, normalizedTrace_mul_comm]
  have s := congrArg (fun T => (normalizedTrace (T * K)).re) hCF
  simp only [add_mul, normalizedTrace_add, Complex.add_re, e,
    mul_assoc F C, normalizedTrace_mul_comm F, mul_assoc C K] at s
  rw [hC, neg_mul, neg_mul, normalizedTrace, normalizedTrace, Matrix.trace_neg, Matrix.trace_neg, neg_div, neg_div, Complex.neg_re,
    Complex.neg_re]
  unfold normalizedTrace at s
  linarith only [s]

section Rectangular
variable [DecidableEq ι] [DecidableEq κ]

theorem matrixIntertwiningEnergy_le_hsNorm_sq [NeZero h] (r : ℕ)
    (U : Fin h → unitaryGroup κ ℂ) (V : Fin h → unitaryGroup ι ℂ)
    (X : Matrix ι κ ℂ) : matrixIntertwiningEnergy r U V X ≤ rectHSNorm r X ^ 2 := by
  unfold matrixIntertwiningEnergy
  calc
    _ ≤ lazyMarkovWeight h * ∑ _j : Fin h, 4 * rectHSNorm r X ^ 2 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (lazyMarkovWeight_nonneg _)
      refine (rectHSNorm_sub_sq_le _ _ _).trans_eq ?_
      rw [rectHSNorm_unitary_mul, rectHSNorm_mul_unitary]
      ring
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        lazyMarkovWeight_mul_card]
      ring

theorem matrixIntertwiningEnergy_add_le (r : ℕ) (U : Fin h → unitaryGroup κ ℂ)
    (V : Fin h → unitaryGroup ι ℂ) (X Y : Matrix ι κ ℂ) :
    matrixIntertwiningEnergy r U V (X + Y) ≤
      2 * matrixIntertwiningEnergy r U V X + 2 * matrixIntertwiningEnergy r U V Y := by
  unfold matrixIntertwiningEnergy
  rw [mul_left_comm 2, mul_left_comm 2, ← mul_add]
  simp only [Finset.mul_sum (a := (2:ℝ)), ← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (lazyMarkovWeight_nonneg _)
  rw [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]
  exact rectHSNorm_add_sq_le _ _ _

end Rectangular

end MIPStar.Connes.MatrixSupport
