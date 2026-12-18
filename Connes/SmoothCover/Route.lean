module

public import Connes.SmoothCover.Family
public import Connes.Cover.Final

/-!
# A selection trajectory with the precision left free

Adapted from Cover.Selection and Cover.Leakage. The terminal low-cut
test only needs A ≤ γ⁴ and the precise exceptional mass inequality.
Neither depends on the formerly fixed exponent 3000. Keep the energy
as an independent conclusion, so two rounding procedures can use the
same estimates.
-/

@[expose] public section
namespace MIPStar.Connes.SmoothCover

open ThomGame.Analysis Cover
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ}

/-- The minimum-rank witnesses are consumed in the last field. -/
structure Route (U : Fin h → UnitaryMatrix d) (n : ℕ) where
  B : CMatrix d
  F : Fin n → CMatrix d
  base : IsStarProjection B
  proj : ∀ i, IsStarProjection (F i)
  mass : (∑ i, matrixTraceReal d (F i)) ≤ 8 / 3
  terminal : (normalizedTrace B).re +
    (normalizedTrace (1 - matrixSpectralCut (state B F n) gamma)).re ≤ gamma
  compression : ∀ i (y : CMatrix d), IsStarProjection y → 2 * y.rank ≤ (F i).rank →
    kappa / 512 * matrixTraceReal d y - 3 * matrixTraceReal d
      ((1 - matrixClosedLowSpectralCut (state B F i) (kappa / 512)) * y) ≤
        matrixCoordinateEnergy U y

variable [NeZero d] [NeZero h]

/-- Apply the stopping test at γ, where the energy only needs to be O(γ⁴). -/
theorem route_terminal {A : ℝ} (ha : A ≤ gamma ^ 4) (U : Fin h → UnitaryMatrix d)
    {R : CMatrix d} (hR : IsStarProjection R)
    (F : Fin n → CMatrix d) (hF : ∀ i, IsStarProjection (F i))
    (hRtrace : matrixTraceReal d (1 - R) ≤ A)
    (he : matrixCoordinateEnergy U (1 - R) + ∑ i, matrixCoordinateEnergy U (F i) ≤ 9 * A)
    (hstop : ¬∃ p, MatrixALTSelectionCandidate U kappa R ((1 - R) + ∑ i, F i) p) :
    (normalizedTrace (1 - R)).re +
      (normalizedTrace (1 - matrixSpectralCut (state (1 - R) F n) gamma)).re ≤ gamma := by
  have hsum : 0 ≤ ∑ i, F i := Finset.sum_nonneg fun i _ => (hF i).nonneg
  have hS := add_nonneg hR.one_sub.nonneg hsum
  have hsqrt : matrixCoordinateEnergy U (CFC.sqrt ((1 - R) + ∑ i, F i)) ≤ 18 * gamma ^ 4 := by
    have h := matrixCoordinateEnergy_selected_sum_sqrt_le U hR F hF
    linarith only [h, he, ha]
  have hb := matrixALT_terminal_coverage U hS hR (le_add_of_nonneg_right hsum)
    kappa_pos kappa_le_one gamma_pos.le gamma_le_one gamma_le_kappa terminal_budget
    (hRtrace.trans ha) hstop hsqrt
  have hc := matrixTraceReal_mono d (matrix_spectral_complement_le_closedLow hS gamma)
  rw [state, matrixExtendFiniteFamily_total]
  simpa only [normalizedTrace_re, matrixTraceReal] using
    (add_le_add (le_refl (matrixTraceReal d (1 - R))) hc).trans hb

/-- FINITE2 (7)–(10), including expansion against the unrounded running sum. -/
theorem route_of_channel {A b : ℝ} (U : Fin h → UnitaryMatrix d)
    (Φ : CMatrix d →CP CMatrix d) (htrace : ∀ X, normalizedTrace (Φ X) = normalizedTrace X)
    (hcontrol : FiniteUCPDefectControl U Φ.toLinearMap kappa b)
    (hp : 0 < A) (ha : A ≤ gamma ^ 4)
    (hd : kappa * b^2 / A + 36 * b^2 / A^2 ≤ A) :
    ∃ n, ∃ a : Route U n,
      matrixCoordinateEnergy U a.B + ∑ i, matrixCoordinateEnergy U (a.F i) ≤ 9 * A := by
  obtain ⟨R, hR, ht, hcorrect⟩ :=
    exists_repair_with_trace_budget U Φ htrace kappa_pos hp hcontrol hd
  obtain ⟨n, _, S, P, F, hzero, hge, hsel, hterm, htotal, _, hFt, hFe⟩ :=
    exists_matrixALTSelection_family U kappa_pos kappa_le_one hp.le hR hcorrect
  have hF (i : Fin n) : IsStarProjection (F i) := (hsel i).2.2.1.1
  have hRtrace : matrixTraceReal d (1 - R) ≤ A := by
    simpa only [normalizedTrace_re, matrixTraceReal] using ht
  have he : matrixCoordinateEnergy U (1 - R) + ∑ i, matrixCoordinateEnergy U (F i) ≤ 9 * A := by
    linarith only [matrixCoordinateEnergy_projection_le_trace U hR.one_sub, hRtrace, hFe]
  rw [htotal] at hterm
  refine ⟨n, ⟨1 - R, F, hR.one_sub, hF, hFt,
    route_terminal ha U hR F hF hRtrace he hterm, ?_⟩, he⟩
  intro i y hy hrank
  have hstep : S i = state (1 - R) F i :=
    matrixFiniteTrajectory_partialSum S F hzero (fun i => (hsel i).2.2.2) i i.isLt.le
  have hgap := matrixProjectionImprovement_rank_lt_twice U
    (hsel i).1.1 (hsel i).1.2.1 (hsel i).2.2.1
  have hr : y.rank < (P i).rank := by omega
  rw [← hstep]
  exact matrixALTSelection_compression_expansion U (hR.one_sub.nonneg.trans (hge i))
    hR (hge i) kappa_pos.le kappa_le_one (hsel i).2.1 hy hr

end MIPStar.Connes.SmoothCover
