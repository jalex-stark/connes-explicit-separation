module

public import GaoYuZhi.MatrixKit
public import Support.Contraction
public import Support.Pairings

/-!
# Additional matrix estimates

The independent C⋆-algebra and Hilbert–Schmidt estimates are in `Support`.
The adapters below use the analysis interface for the spectral cuts, Markov
energy, ranks and rectangular polar decomposition.
-/

@[expose] public section

namespace MIPStar.Connes.MatrixKit
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra
open scoped AltPort.CPCompat

variable {d h : ℕ}

theorem matrix_spectral_complement_trace_le_closedLow {A : CMatrix d} (hA : 0 ≤ A) (s : ℝ) :
    (normalizedTrace (1 - matrixSpectralCut A s)).re ≤
      (normalizedTrace (matrixClosedLowSpectralCut A s)).re :=
  normalizedTrace_re_mono (matrix_spectral_complement_le_closedLow hA s)

theorem matrixCoordinateEnergy_partialIsometry_initial_le (U : Fin h → UnitaryMatrix d)
    {X : CMatrix d} (hX : IsStarProjection (Xᴴ * X)) :
    matrixCoordinateEnergy U (Xᴴ * X) ≤ 4 * matrixCoordinateEnergy U X := by
  have hx : matrixOpNorm (star X) ≤ 1 := (matrixOpNorm_star X).trans_le
    (matrixPartialIsometry_norm_le_one hX)
  have bound (j : Fin h) := hsNorm_unitary_commutator_gram_le (U j) (star X) hx
  simp only [star_star, hsNorm_unitary_commutator_star] at bound
  change matrixCoordinateEnergy U (star X * X) ≤ _
  rw [matrixCoordinateEnergy, matrixCoordinateEnergy, mul_left_comm (4 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (lazyMarkovWeight_nonneg h)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
    pow_le_pow_left₀ (hsNorm_nonneg _) (bound j) 2

theorem matrixCoordinateEnergy_selfAdjoint_add_I_smul [NeZero d] (U : Fin h → UnitaryMatrix d)
    {A B : CMatrix d} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    matrixCoordinateEnergy U (A + Complex.I • B) =
      matrixCoordinateEnergy U A + matrixCoordinateEnergy U B := by
  simp only [matrixCoordinateEnergy, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact hsNorm_commutator_re_im (U j) hA hB

theorem matrixProjection_rank_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsStarProjection P) (hne : P ≠ 0) : 0 < P.rank := by
  have ht := matrixTraceReal_projection_pos Nat.one_pos hP hne
  rw [matrixTraceReal_projection_rank _ hP, Nat.cast_one, div_one] at ht
  exact_mod_cast ht

theorem matrixProjection_trace_le_half_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (hr : 0 < r) {P Q : Matrix ι ι ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    matrixTraceReal r P ≤ matrixTraceReal r Q / 2 ↔ 2 * P.rank ≤ Q.rank := by
  rw [matrixTraceReal_projection_rank r hP, matrixTraceReal_projection_rank r hQ, le_div_iff₀
    (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hr : (0 : ℝ) < r), mul_comm]
  norm_cast

theorem matrixProjection_rank_sub_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hle : Q ≤ P) (hne : Q ≠ 0) : (P - Q).rank < P.rank := by
  have h := matrixProjection_rank_sub_add hP hQ hle
  exact (Nat.lt_add_of_pos_right (matrixProjection_rank_pos hQ hne)).trans_eq h

theorem rectHSNorm_rectAbs_commutator_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (r : ℕ)
    (U : Matrix.unitaryGroup κ ℂ) (V : Matrix.unitaryGroup ι ℂ) (X : Matrix ι κ ℂ) :
    rectHSNorm r (U.val * matrixRectAbs X - matrixRectAbs X * U.val) ^ 2 ≤
      2 * rectHSNorm r (V.val * X - X * U.val) ^ 2 := by
  rw [matrixRectAbs_unitary_right_intertwine, ← Matrix.mul_sub, rectHSNorm_unitary_mul,
    ← matrixRectAbs_unitary_left V X]
  exact rectHSNorm_rectAbs_sub_sq_le r _ _

theorem matrixIntertwiningEnergy_rectAbs_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {h : ℕ} (r : ℕ)
    (U : Fin h → Matrix.unitaryGroup κ ℂ) (V : Fin h → Matrix.unitaryGroup ι ℂ)
    (X : Matrix ι κ ℂ) :
    matrixIntertwiningEnergy r U U (matrixRectAbs X) ≤ 2 * matrixIntertwiningEnergy r U V X := by
  rw [matrixIntertwiningEnergy, matrixIntertwiningEnergy, mul_left_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (lazyMarkovWeight_nonneg h)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ rectHSNorm_rectAbs_commutator_sq_le r (U j) (V j) X

theorem matrixCoordinateEnergy_projection_sum_sqrt_le {μ : Type*} [Fintype μ] [DecidableEq μ]
    {d h : ℕ} (U : Fin h → UnitaryMatrix d) (F : μ → CMatrix d)
    (hF : ∀ i, IsStarProjection (F i)) :
    matrixCoordinateEnergy U (CFC.sqrt (∑ i, F i)) ≤ 2 * ∑ i, matrixCoordinateEnergy U (F i) := by
  have h := (matrixIntertwiningEnergy_rectAbs_le d U
    (fun j ↦ matrixProjectionBlockUnitary d hF (U j)) (matrixProjectionColumn hF)).trans
    (mul_le_mul_of_nonneg_left (matrixProjectionColumn_energy_le d hF U) (by norm_num))
  simpa only [matrixIntertwiningEnergy_eq_coordinate, matrixRectAbs, matrixProjectionColumn_gram]
    using h

end MIPStar.Connes.MatrixKit

namespace MIPStar.Connes.AltPort

export MatrixKit (
  realRightNormFactor realRightNormFactor_continuous realRightNormFactor_eq_one
  realRightNormFactor_square_bound cstarRightNormClamp cstarRightNormClamp_gram
  cstarRightNormClamp_norm_le cstarRightNormClamp_eq_self map_cstarRightNormClamp
  exists_cstar_exact_norm_lift
  matrix_spectral_complement_trace_le_closedLow
  hsNorm_commutator_mul_le hsNorm_unitary_commutator_star hsNorm_unitary_commutator_gram_le
  matrixPartialIsometry_norm_le_one matrixCoordinateEnergy_partialIsometry_initial_le
  normalizedTrace_pairing_smul exists_matrixHS_positive_rescaling
  normalizedTrace_selfAdjoint_real matrix_selfAdjoint_center
  hsNorm_selfAdjoint_add_I_smul_sq matrixCoordinateEnergy_selfAdjoint_add_I_smul
  hsNorm_center_selfAdjoint_add_I_smul_sq
  matrixTraceReal_projection_eq_zero_iff matrixTraceReal_projection_pos
  matrixProjection_rank_pos matrixProjection_trace_le_half_iff matrixProjection_rank_sub_lt
  rectHSNorm_rectAbs_commutator_sq_le matrixIntertwiningEnergy_rectAbs_le
  matrixCoordinateEnergy_projection_sum_sqrt_le
  matrixProjection_overlap_trace hsNorm_star_mul_sq_trace matrixPartialIsometries_overlap_mass
  norm_normalizedTrace_pairing_le matrixOrthogonal_perturbed_pairing
  matrixOrthogonal_close_pairing_sq matrix_sqrt_mono
)

end MIPStar.Connes.AltPort
