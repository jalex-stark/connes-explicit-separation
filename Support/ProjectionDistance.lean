module

public import Support.ProjectionOrder

/-! # Distances and compressions of projections -/

@[expose] public section

namespace MIPStar.Connes.MatrixKit
open Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {d : ℕ}

theorem hsNorm_sub_sq_selfAdjoint {X Y : CMatrix d} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    hsNorm (X - Y) ^ 2 =
      (normalizedTrace (X * X)).re - 2 * (normalizedTrace (X * Y)).re + (normalizedTrace (Y * Y)).re := by
  simp only [normalizedTrace_re]
  exact rectHSNorm_sub_sq_hermitian _ hX.isHermitian hY.isHermitian

theorem hsNorm_projection_sq {P : CMatrix d} (hP : IsStarProjection P) :
    hsNorm P ^ 2 = (normalizedTrace P).re := by
  have h := normalizedTrace_gram P
  rw [hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq] at h
  rw [h, Complex.ofReal_re]

theorem matrixProjection_diagonal_bounds {P : CMatrix d} (hP : IsStarProjection P) (i : Fin d) :
    0 ≤ (P i i).re ∧ (P i i).re ≤ 1 := by
  have hl : 0 ≤ P i i := (Matrix.nonneg_iff_posSemidef.mp hP.nonneg).diag_nonneg
  have hu : 0 ≤ (1 - P) i i := (Matrix.nonneg_iff_posSemidef.mp hP.one_sub_nonneg).diag_nonneg
  constructor
  · exact (Complex.le_def.mp hl).1
  · simpa only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.zero_re,
      Complex.one_re, sub_nonneg] using (Complex.le_def.mp hu).1

theorem normalizedTrace_diagonal_mul_real (e : Fin d → ℝ) (P : CMatrix d) :
    (normalizedTrace (Matrix.diagonal (fun i => (e i : ℂ)) * P)).re =
      (∑ i, e i * (P i i).re) / (d : ℝ) := by
  simp [normalizedTrace_re, Matrix.trace, Complex.re_sum, Matrix.diagonal_mul, Complex.mul_re]

theorem hsNorm_diagonal_sub_projection_sq (e : Fin d → ℝ) {P : CMatrix d} (hP : IsStarProjection P) :
    hsNorm (Matrix.diagonal (fun i => (e i : ℂ)) - P) ^ 2 =
      (∑ i, (e i ^ 2 * (1 - (P i i).re) + (1 - e i) ^ 2 * (P i i).re)) / (d : ℝ) := by
  let D := Matrix.diagonal (fun i ↦ (e i : ℂ))
  have hd : IsSelfAdjoint D := by
    change Dᴴ = D
    simp [D]
  rw [hsNorm_sub_sq_selfAdjoint hd hP.isSelfAdjoint, hP.isIdempotentElem.eq,
    normalizedTrace_diagonal_mul_real, normalizedTrace_diagonal_mul_real, normalizedTrace_re,
    Matrix.trace, Complex.re_sum, ← mul_div_assoc, ← sub_div, ← add_div, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [D]
  ring

theorem matrixProjection_trace_difference_le {P Q : CMatrix d}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    |(normalizedTrace P).re - (normalizedTrace Q).re| ≤ hsNorm (P - Q) ^ 2 := by
  have hp := normalizedTrace_mul_re_mono hP.nonneg hQ.le_one
  have hq := normalizedTrace_mul_re_mono hQ.nonneg hP.le_one
  rw [mul_one] at hp
  rw [mul_one, normalizedTrace_mul_comm Q P] at hq
  rw [hsNorm_sub_sq_selfAdjoint hP.isSelfAdjoint hQ.isSelfAdjoint,
    hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq, abs_le]
  constructor <;> linarith

theorem matrixProjection_norm_le_one {P : CMatrix d} (hP : IsStarProjection P) :
    matrixOpNorm P ≤ 1 :=
  matrixPartialIsometry_norm_le_one (by
    rw [show Pᴴ = P from hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
    exact hP)

theorem matrixProjection_compression_hsNorm_le (P X : CMatrix d) (hP : IsStarProjection P) :
    hsNorm (P * X * P) ≤ hsNorm X := by
  have hp := matrixProjection_norm_le_one hP
  exact (hsNorm_mul_le_right _ _).trans ((mul_le_of_le_one_right (hsNorm_nonneg _) hp).trans
    ((hsNorm_mul_le_left _ _).trans (mul_le_of_le_one_left (hsNorm_nonneg _) hp)))

theorem matrixProjection_compression_trace_bound (P X : CMatrix d) (hP : IsStarProjection P)
    (hX : matrixOpNorm X ≤ 1) : hsNorm (P * X * P) ≤ Real.sqrt (normalizedTrace P).re := by
  rw [← hsNorm_projection_sq hP, Real.sqrt_sq (hsNorm_nonneg _)]
  exact (hsNorm_mul_le_left _ _).trans (mul_le_of_le_one_left (hsNorm_nonneg _)
    ((matrixOpNorm_mul_le _ _).trans (mul_le_one₀ (matrixProjection_norm_le_one hP)
      (matrixOpNorm_nonneg _) hX)))

theorem matrixProjection_compression_loss (P X : CMatrix d) (hP : IsStarProjection P)
    (hX : matrixOpNorm X ≤ 1) :
    hsNorm (X - P * X * P) ≤ Real.sqrt (2 * (normalizedTrace (1 - P)).re) := by
  let R := 1 - P
  have hl : hsNorm (R * X) ≤ hsNorm R :=
    (hsNorm_mul_le_right _ _).trans (mul_le_of_le_one_right (hsNorm_nonneg _) hX)
  have hr : hsNorm (P * X * R) ≤ hsNorm R :=
    (hsNorm_mul_le_left _ _).trans (mul_le_of_le_one_left (hsNorm_nonneg _)
      ((matrixOpNorm_mul_le _ _).trans (mul_le_one₀ (matrixProjection_norm_le_one hP)
        (matrixOpNorm_nonneg _) hX)))
  have hcross : (R * X)ᴴ * (P * X * R) = 0 := by
    rw [Matrix.conjTranspose_mul, show Rᴴ = R from hP.one_sub.isSelfAdjoint.star_eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc R, ← Matrix.mul_assoc R, hP.one_sub_mul_self,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero]
  have split : X - P * X * P = R * X - -(P * X * R) := by
    simp only [R, sub_mul, one_mul, mul_sub, mul_one, sub_neg_eq_add]
    abel
  apply Real.le_sqrt_of_sq_le
  rw [split, ← rectHSNorm_eq_hsNorm, rectHSNorm_sub_sq, Matrix.mul_neg (R * X)ᴴ, hcross, neg_zero,
    matrixTraceReal_zero, matrixTraceReal_gram, matrixTraceReal_gram, rectHSNorm_neg,
    rectHSNorm_eq_hsNorm, rectHSNorm_eq_hsNorm, ← hsNorm_projection_sq hP.one_sub]
  change hsNorm (R * X) ^ 2 + hsNorm (P * X * R) ^ 2 - 2 * 0 ≤ 2 * hsNorm R ^ 2
  linarith [pow_le_pow_left₀ (hsNorm_nonneg _) hl 2, pow_le_pow_left₀ (hsNorm_nonneg _) hr 2]

theorem matrixProjection_compression_bounds {b y : CMatrix d}
    (hb : IsStarProjection b) (hy : IsStarProjection y) :
    0 ≤ b * y * b ∧ b * y * b ≤ 1 := by
  refine ⟨hb.isSelfAdjoint.conjugate_nonneg hy.nonneg, ?_⟩
  apply (hb.isSelfAdjoint.conjugate_le_conjugate hy.le_one).trans
  rw [mul_one, hb.isIdempotentElem.eq]
  exact hb.le_one

theorem matrixCorner_mass_le_scalar_error [NeZero d] {P : CMatrix d}
    (hP : IsStarProjection P) (hne : P ≠ 0) (X : CMatrix d) :
    hsNorm X ^ 2 ≤ 2 * hsNorm (X - (normalizedTrace X / normalizedTrace P) • P) ^ 2 +
      2 * (‖normalizedTrace X‖ ^ 2 / (normalizedTrace P).re) := by
  let c := normalizedTrace X / normalizedTrace P
  have hp := matrixProjection_trace_re_pos hP hne
  have hc : hsNorm (c • P) ^ 2 = ‖normalizedTrace X‖ ^ 2 / (normalizedTrace P).re := by
    have hr : ‖normalizedTrace P‖ = (normalizedTrace P).re := by
      calc
        _ = ‖((normalizedTrace P).re : ℂ)‖ := congrArg norm
          (normalizedTrace_selfAdjoint_real hP.isSelfAdjoint).symm
        _ = _ := by rw [Complex.norm_real, Real.norm_of_nonneg hp.le]
    rw [hsNorm_smul, mul_pow, hsNorm_projection_sq hP]
    unfold c
    rw [norm_div, hr, div_pow]
    field_simp
  have h := hsNorm_add_sq_le_two (X - c • P) (c • P)
  rwa [sub_add_cancel, hc] at h

end MIPStar.Connes.MatrixKit
