module

public import Connes.Cover.Leakage
public import Connes.GyzInterface

/-!
# Positive-part coverage

The trace comparison and telescoping argument adapt Gao–Yu–Zhi's
MatrixCoverageBounds, MatrixResolventFamilies and MatrixResolventCoverage,
pinned in AltPort. We keep the full positive-part trace at the comparison
step. This is what FINITE2 needs for the stacked map.
-/

@[expose] public section
namespace MIPStar.Connes.Cover

open MIPStar.Connes.AltPort
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {s : ℝ}

/-- Subadditivity of the positive-part trace, with no commutation assumptions. -/
theorem positive_trace_comparison {ι : Type*} [Fintype ι]
    (D Q : ι → CMatrix d) (hD : ∀ i, IsSelfAdjoint (D i))
    (hQ : ∀ i, IsStarProjection (Q i)) (hD1 : (∑ i, D i) ≤ 1) :
    (normalizedTrace (1 - ∑ i, Q i : CMatrix d)⁺).re ≤
      (normalizedTrace (1 - ∑ i, D i)).re + ∑ i, (normalizedTrace (D i - Q i)⁺).re := by
  have hDsum : IsSelfAdjoint (∑ i, D i) := isSelfAdjoint_sum _ (fun i _ => hD i)
  have hdiff : IsSelfAdjoint (∑ i, (D i - Q i)) :=
    isSelfAdjoint_sum _ (fun i _ => (hD i).sub (hQ i).isSelfAdjoint)
  have h1 : IsSelfAdjoint (1 : CMatrix d) := by simp [isSelfAdjoint_iff]
  have he : 1 - ∑ i, Q i = (1 - ∑ i, D i) + ∑ i, (D i - Q i) := by
    rw [Finset.sum_sub_distrib]
    abel
  have hp := normalizedTrace_posPart_add_le (h1.sub hDsum) hdiff
  have hsum := normalizedTrace_posPart_sum_le Finset.univ (fun i => D i - Q i)
    (fun i _ => (hD i).sub (hQ i).isSelfAdjoint)
  have hpos : (1 - ∑ i, D i)⁺ = 1 - ∑ i, D i :=
    (CFC.posPart_eq_self _).mpr (sub_nonneg.mpr hD1)
  rw [he]
  rw [hpos] at hp
  exact hp.trans (add_le_add le_rfl hsum)

namespace Selection

variable (a : Selection U n)

/-- Telescoping the inverse updates loses at most 2γ of normalized mass. -/
theorem missing_mass [NeZero d] :
    (normalizedTrace (1 - ∑ i : Fin n, a.difference i)).re ≤ 2 * gamma := by
  have hstart := normalizedTrace_re_mono
    (matrixPositiveResolvent_projection_missing_le (sq_pos_of_pos gamma_pos) a.base)
  have hend := matrixPositiveResolvent_low_cut_trace_le gamma_pos (a.state_nonneg n)
  have he : (normalizedTrace (1 - ∑ i : Fin n, a.difference i)).re =
      (normalizedTrace (1 - gamma ^ 2 • matrixPositiveResolvent (gamma ^ 2) a.B)).re +
      (normalizedTrace (gamma ^ 2 • matrixPositiveResolvent (gamma ^ 2) (state a.B a.F n))).re := by
    rw [Fin.sum_univ_eq_sum_range, difference, matrixResolventDifferenceFamily_sum, smul_sub,
      sub_sub_eq_add_sub, normalizedTrace_sub, normalizedTrace_add,
      normalizedTrace_sub, Complex.sub_re, Complex.add_re, Complex.sub_re]
    unfold state extended
    ring
  linarith only [he, hstart, hend, a.terminal]

/-- The total loss in positive-part trace is at most 8γ, including rounding. -/
theorem coverage [NeZero d] (hs : s ∈ Set.Icc gamma (2 * gamma)) :
    (normalizedTrace (1 - ∑ i, a.cut s i : CMatrix d)⁺).re ≤ 8 * gamma := by
  have h := positive_trace_comparison (fun i : Fin n => a.difference i) (a.cut s)
    (fun i => (a.difference_nonneg i).isSelfAdjoint) (a.cut_proj s) a.difference_sum_le
  have hb := matrixResolventSpectralProjection_rounding_gamma_le gamma_pos a.base
    a.extended a.extended_proj n a.extended_mass hs
  exact h.trans ((add_le_add a.missing_mass hb).trans (by linarith))

end Selection
end MIPStar.Connes.Cover
