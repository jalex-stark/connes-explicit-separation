module

public import Connes.FineCut.Window

/-!
# The mass of pairs straddling the chosen range

Use the row and column identities for Gao–Yu–Zhi's matrix energy weights
and their diagonal projection distance formula. All normalizations remain
at the original dimension d, including the distance to P.
-/

@[expose] public section
namespace MIPStar.Connes.FineCut

open ThomGame.Analysis MeasureTheory Set
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d h : ℕ} {m a b : ℝ} {X P : CMatrix d}

theorem eigenvalue_error (hX : Matrix.IsHermitian X) (hP : IsStarProjection P) :
    (∑ i, defect (hX.eigenvalues i)) / d ≤ hsNorm (X - P)^2 := by
  let V : UnitaryMatrix d := hX.eigenvectorUnitary
  let Q := matrixUnitaryConjugation V⁻¹ P
  have hQ : IsStarProjection Q := IsStarProjection.map hP (Unitary.conjStarAlgAut ℂ (CMatrix d) V⁻¹)
  have heX : matrixUnitaryConjugation V⁻¹ X = Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) :=
    hX.conjStarAlgAut_star_eigenvectorUnitary
  rw [← matrixUnitaryConjugation_hsNorm V⁻¹ (X - P), map_sub, heX,
    hsNorm_diagonal_sub_projection_sq _ hQ]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    defect_le _ _ (matrixProjection_diagonal_bounds hQ i).1
      (matrixProjection_diagonal_bounds hQ i).2) (Nat.cast_nonneg d)

variable [NeZero h]

theorem weight_sum (U : Fin h → UnitaryMatrix d) (f : Fin d → ℝ) :
    2 * (∑ i, ∑ j, matrixEnergyWeight U i j * (f i + f j)) = (∑ i, f i) / d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  haveI : NeZero d := ⟨hd⟩
  have hr : (∑ i, ∑ j, matrixEnergyWeight U i j * f i) =
      (4 * (d : ℝ))⁻¹ * ∑ i, f i := by
    simp only [← Finset.sum_mul, matrixEnergyWeight_row_sum, ← Finset.mul_sum]
  have hc : (∑ i, ∑ j, matrixEnergyWeight U i j * f j) =
      (4 * (d : ℝ))⁻¹ * ∑ i, f i := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, matrixEnergyWeight_col_sum, ← Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib, hr, hc, div_eq_mul_inv, mul_inv_rev]
  ring

noncomputable def mass (hX : Matrix.IsHermitian X) (U : Fin h → UnitaryMatrix d)
    (a b : ℝ) : ℝ :=
  ∑ i, ∑ j, active a b (matrixEnergyWeight (matrixEigenbasisTuple hX U) i j)
    (hX.eigenvalues i) (hX.eigenvalues j)

theorem mass_le (U : Fin h → UnitaryMatrix d) (hX : Matrix.IsHermitian X)
    (hP : IsStarProjection P) (hm : 0 ≤ m) (ha : m ≤ a) (hb : b ≤ 1 - m) :
    m^2 * mass hX U a b ≤ 2 * matrixCoordinateEnergy U X + hsNorm (X - P)^2 := by
  let W := matrixEigenbasisTuple hX U
  let e := hX.eigenvalues
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      active_bound hm ha hb (e i) (e j) _ (matrixEnergyWeight_nonneg W i j)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hh
  rw [mul_add 2 _ _, weight_sum W (fun i => defect (e i))] at hh
  rw [matrixCoordinateEnergy_spectral hX]
  exact hh.trans (add_le_add le_rfl (eigenvalue_error hX hP))

end MIPStar.Connes.FineCut
