module

public import Connes.FineCut.Straddle

/-!
# A common threshold near a family of projections

As in Gao–Yu–Zhi's MatrixFamilySpectralCoarea, put the spectral pairs
in one product type and use a single averaged threshold. The improved
active mass counts only pairs that can straddle the prescribed range.
-/

@[expose] public section
namespace MIPStar.Connes.FineCut

open ThomGame.Analysis MeasureTheory Set
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d h : ℕ} [NeZero h] {m a b : ℝ} {ι : Type*} [Fintype ι]

theorem coarea (X P : ι → CMatrix d) (hX : ∀ i, Matrix.IsHermitian (X i))
    (hP : ∀ i, IsStarProjection (P i)) (U : Fin h → UnitaryMatrix d)
    (hm : 0 < m) (ha : m ≤ a) (hb : b ≤ 1 - m) (hab : a ≤ b) :
    (∫ s in a..b, ∑ i, matrixCoordinateEnergy U (matrixSpectralCut (X i) s)) ≤
      Real.sqrt (((2 * (∑ i, matrixCoordinateEnergy U (X i)) + ∑ i, hsNorm (X i - P i)^2) / m^2)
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
  apply (le_div_iff₀ (sq_pos_of_pos hm)).mpr
  rw [mul_comm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => mass_le U (hX i) (hP i) hm.le ha hb

theorem choose_cut (X P : ι → CMatrix d) (hX : ∀ i, Matrix.IsHermitian (X i))
    (hP : ∀ i, IsStarProjection (P i)) (U : Fin h → UnitaryMatrix d)
    (hm : 0 < m) (ha : m ≤ a) (hb : b ≤ 1 - m) (hab : a < b) :
    ∃ s ∈ Icc a b, (∑ i, matrixCoordinateEnergy U (matrixSpectralCut (X i) s)) ≤
      Real.sqrt (((2 * (∑ i, matrixCoordinateEnergy U (X i)) + ∑ i, hsNorm (X i - P i)^2) / m^2)
        * ∑ i, matrixCoordinateEnergy U (X i)) / (b-a) := by
  obtain ⟨s,hs,h⟩ := exists_le_intervalIntegral_average hab
    (matrixFamilySpectralCut_energy_intervalIntegrable X hX U a b)
  exact ⟨s,hs,h.trans (div_le_div_of_nonneg_right
    (coarea _ _ hX hP U hm ha hb hab.le) (sub_nonneg.mpr hab.le))⟩

theorem choose_thirds {X P : CMatrix d} (U : Fin h → UnitaryMatrix d)
    (hX : Matrix.IsHermitian X) (hP : IsStarProjection P) :
    ∃ s ∈ Icc (1/3:ℝ) (2/3), matrixCoordinateEnergy U (matrixSpectralCut X s) ≤
      9 * Real.sqrt ((2 * matrixCoordinateEnergy U X + hsNorm (X-P)^2) *
        matrixCoordinateEnergy U X) := by
  obtain ⟨s,hs,h⟩ := choose_cut (fun _ : Unit => X) (fun _ => P)
    (fun _ => hX) (fun _ => hP) U (by norm_num : (0:ℝ) < 1/3) le_rfl
      (by norm_num : (2:ℝ)/3 ≤ 1 - 1/3) (by norm_num)
  simp only [Fintype.sum_unique] at h
  refine ⟨s,hs,h.trans_eq ?_⟩
  rw [div_mul_eq_mul_div, Real.sqrt_div (by
    exact mul_nonneg (add_nonneg (mul_nonneg (by norm_num)
      (matrixCoordinateEnergy_nonneg _ _)) (sq_nonneg _)) (matrixCoordinateEnergy_nonneg _ _)),
    Real.sqrt_sq (by norm_num)]
  ring

end MIPStar.Connes.FineCut
