module

public import Connes.Weighted.Window

@[expose] public section
/-! Window coarea for the matrix tuple. The change of basis follows
Gao–Yu–Zhi, ThomGame/Analysis/MatrixSpectralRounding.lean and
MatrixSpectralCoarea.lean, 714041680d5a7125d0f475d63241e433fce65713,
via ThomGame.Analysis. The comparison projection may fail to commute with X. -/
namespace MIPStar.Connes.Weighted

open ThomGame.Analysis Finset MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d h : ℕ} {X P : CMatrix d}

theorem mismatch_eq (hx : Matrix.IsHermitian X) (hp : IsStarProjection P) :
    ∃ b : Fin d → ℝ, (∀ i, 0 ≤ b i ∧ b i ≤ 1) ∧
    (∑ i, mismatch (hx.eigenvalues i) (b i)) / d = hsNorm (X-P)^2 := by
  let V := hx.eigenvectorUnitary
  let Q := matrixUnitaryConjugation V⁻¹ P
  have hq : IsStarProjection Q := IsStarProjection.map hp
    (Unitary.conjStarAlgAut ℂ (CMatrix d) V⁻¹)
  refine ⟨fun i => (Q i i).re, matrixProjection_diagonal_bounds hq, ?_⟩
  have he : matrixUnitaryConjugation V⁻¹ X =
      Matrix.diagonal (fun i => (hx.eigenvalues i : ℂ)) :=
    hx.conjStarAlgAut_star_eigenvectorUnitary
  rw [← matrixUnitaryConjugation_hsNorm V⁻¹ (X-P), map_sub,he]
  exact (hsNorm_diagonal_sub_projection_sq hx.eigenvalues hq).symm

variable [NeZero h]

theorem mismatch_sum (V : Fin h → UnitaryMatrix d) (f : Fin d → ℝ) :
    (∑ i, ∑ j, matrixEnergyWeight V i j * f i) = ((∑ i, f i) / d) / 4 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  haveI : NeZero d := ⟨hd⟩
  simp only [← Finset.sum_mul, matrixEnergyWeight_row_sum, ← Finset.mul_sum]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem mass_bound (hx : Matrix.IsHermitian X) (hp : IsStarProjection P)
    (U : Fin h → UnitaryMatrix d) :
    (∑ i, ∑ j, gate (matrixEnergyWeight (matrixEigenbasisTuple hx U) i j)
      (hx.eigenvalues i) (hx.eigenvalues j)) ≤
      36 * (matrixCoordinateEnergy U X + hsNorm (X-P)^2/4) := by
  obtain ⟨b,hb,hq⟩ := mismatch_eq hx hp
  rw [matrixCoordinateEnergy_spectral hx, ← hq,
    ← mismatch_sum (matrixEigenbasisTuple hx U) (fun i => mismatch (hx.eigenvalues i) (b i))]
  simp only [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    gate_mass (matrixEnergyWeight_nonneg _ _ _) (hb i).1 (hb i).2

theorem matrix_window_coarea (hx : Matrix.IsHermitian X) (hp : IsStarProjection P)
    (U : Fin h → UnitaryMatrix d) :
    (∫ s in (1/3:ℝ)..(2/3:ℝ), matrixCoordinateEnergy U (matrixSpectralCut X s)) ≤
      Real.sqrt (36 * (matrixCoordinateEnergy U X + hsNorm (X-P)^2/4) *
        matrixCoordinateEnergy U X) := by
  have hm := mass_bound hx hp U
  have hm' : (∑ p : Fin d × Fin d, gate (matrixEnergyWeight (matrixEigenbasisTuple hx U)
      p.1 p.2) (hx.eigenvalues p.1) (hx.eigenvalues p.2)) ≤
      36 * (matrixCoordinateEnergy U X + hsNorm (X-P)^2/4) := by
    rw [Fintype.sum_prod_type]
    exact hm
  have v := window_coarea
    (fun p : Fin d × Fin d => matrixEnergyWeight (matrixEigenbasisTuple hx U) p.1 p.2)
    (fun p => hx.eigenvalues p.1) (fun p => hx.eigenvalues p.2)
    (fun p => matrixEnergyWeight_nonneg _ p.1 p.2) hm'
  simp only [Fintype.sum_prod_type, ← matrixSpectralCut_energy hx,
    ← matrixCoordinateEnergy_spectral hx] at v
  exact v

#print axioms matrix_window_coarea
end MIPStar.Connes.Weighted
