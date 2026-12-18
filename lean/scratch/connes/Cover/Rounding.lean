module

public import scratch.connes.Cover.Coverage
public import scratch.connes.AltPort.MatrixResolventFamilyEnergy
public import scratch.connes.AltPort.MatrixResolventRoundingThreshold

/-!
# A common cut with small total energy

The GYZ family estimate with coefficient 9376 suffices for the stated dyadic
bounds. The rank, trace, and leakage estimates hold at this same cut.
-/
@[expose] public section
namespace MIPStar.Connes.Cover.Selection

open MIPStar.Connes.AltPort
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} [NeZero d] {U : Fin h → UnitaryMatrix d} (a : Selection U n)

/-- Total energy in the inverse increments before rounding. -/
theorem difference_energy :
    (∑ i : Fin n, matrixCoordinateEnergy U (a.difference i)) ≤ (1 / 2 : ℝ) ^ 1862 := by
  have h := matrixResolventDifferenceFamily_energy_fin_sum_le
    (sq_pos_of_pos gamma_pos) gamma_square_le_one a.base a.extended a.extended_proj U n
  rw [extended, matrixExtendFiniteFamily_sum a.F (matrixCoordinateEnergy U)] at h
  exact h.trans ((mul_le_mul_of_nonneg_left a.energy
    (div_nonneg (by norm_num) (by positivity))).trans resolvent_budget)

variable [NeZero h]

/-- All three estimates of FINITE2 (12) at one common threshold. -/
theorem exists_threshold :
    ∃ s ∈ Set.Icc gamma (2 * gamma),
      (∑ i, matrixCoordinateEnergy U (a.cut s i)) ≤ (1 / 2 : ℝ) ^ 721 ∧
      (∑ i : Fin n, (normalizedTrace (state a.B a.F i ^ 2 * a.cut s i)).re) ≤ 3 * gamma ∧
      (normalizedTrace (1 - ∑ i, a.cut s i : CMatrix d)⁺).re ≤ 8 * gamma := by
  obtain ⟨s, hs, hround⟩ := exists_matrixResolventRounding_energy_le gamma_pos a.base
    a.extended a.extended_proj n U
  exact ⟨s, hs, hround.trans (round_budget a.difference_energy),
    matrixResolventSpectralProjection_weighted_gamma_le gamma_pos a.base
      a.extended a.extended_proj n a.extended_mass hs,
    a.coverage hs⟩

/-- Package the fields used by the stacked map and the gap argument. -/
theorem exists_cover (a : Selection U n) : Nonempty (OverlapCover U n) := by
  obtain ⟨s, hs, he, _, hc⟩ := a.exists_threshold
  have hcov : (normalizedTrace (1 - ∑ i, a.cut s i : CMatrix d)⁺).re ≤ 9 * gamma :=
    hc.trans (by linarith only [gamma_pos])
  exact ⟨⟨a.cut s, a.cut_proj s, a.sum_rank hs.1, he, hcov, a.sum_le hs.1,
    a.expansion hs.1⟩⟩

end MIPStar.Connes.Cover.Selection
