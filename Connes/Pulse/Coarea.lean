module

public import Connes.Pulse.Active

/-!
# A common threshold for positive contractions

As in Gao–Yu–Zhi's MatrixFamilySpectralCoarea, put the spectral pairs
in one product type and use a single averaged threshold. Control the active mass
using the variance estimate proved in Pulse.Active.
-/

@[expose] public section
namespace MIPStar.Connes.Pulse

open ThomGame.Analysis MeasureTheory Set FineCut
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d h : ℕ} [NeZero h] {m a b : ℝ} {ι : Type*} [Fintype ι]

theorem coarea (X : ι → CMatrix d) (hX : ∀ i, Matrix.IsHermitian (X i))
    (hp : ∀ i, 0 ≤ X i) (hu : ∀ i, X i ≤ 1) (U : Fin h → UnitaryMatrix d)
    (hm : 0 < m) (ha : 1/2 ≤ a) (hb : b ≤ 1 - m) (hab : a ≤ b) :
    (∫ s in a..b, ∑ i, matrixCoordinateEnergy U (matrixSpectralCut (X i) s)) ≤
      Real.sqrt ((((∑ i, matrixCoordinateEnergy U (X i)) + ∑ i, variance (X i) / 2) / m)
        * ∑ i, matrixCoordinateEnergy U (X i)) := by
  have he := weighted_coarea hab
    (fun j : ι × (Fin d × Fin d) =>
      matrixEnergyWeight (matrixEigenbasisTuple (hX j.1) U) j.2.1 j.2.2)
    (fun j => (hX j.1).eigenvalues j.2.1) (fun j => (hX j.1).eigenvalues j.2.2)
    (fun _ => matrixEnergyWeight_nonneg _ _ _)
  have hi : (∫ s in a..b, ∑ i, matrixCoordinateEnergy U (matrixSpectralCut (X i) s)) ≤
      Real.sqrt ((∑ i, mass (hX i) U a b) * ∑ i, matrixCoordinateEnergy U (X i)) := by
    simpa only [Fintype.sum_prod_type, mass, matrixSpectralCut_energy (hX _),
      matrixCoordinateEnergy_spectral (hX _)] using he
  refine hi.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun i _ => matrixCoordinateEnergy_nonneg _ _)))
  apply (le_div_iff₀ hm).mpr
  rw [mul_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => mass_le U (hX i) (hp i) (hu i) ha hab hb

theorem choose_cut (X : ι → CMatrix d) (hX : ∀ i, Matrix.IsHermitian (X i))
    (hp : ∀ i, 0 ≤ X i) (hu : ∀ i, X i ≤ 1) (U : Fin h → UnitaryMatrix d)
    (hm : 0 < m) (ha : 1/2 ≤ a) (hb : b ≤ 1 - m) (hab : a < b) :
    ∃ s ∈ Icc a b, (∑ i, matrixCoordinateEnergy U (matrixSpectralCut (X i) s)) ≤
      Real.sqrt ((((∑ i, matrixCoordinateEnergy U (X i)) + ∑ i, variance (X i) / 2) / m)
        * ∑ i, matrixCoordinateEnergy U (X i)) / (b-a) := by
  obtain ⟨s,hs,h⟩ := exists_le_intervalIntegral_average hab
    (matrixFamilySpectralCut_energy_intervalIntegrable X hX U a b)
  exact ⟨s,hs,h.trans (div_le_div_of_nonneg_right
    (coarea _ hX hp hu U hm ha hb hab.le) (sub_nonneg.mpr hab.le))⟩

end MIPStar.Connes.Pulse
