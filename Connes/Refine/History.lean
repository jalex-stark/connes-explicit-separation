module

public import Connes.Refine.Numbers
public import Connes.SmoothCover.Route
public import Connes.GyzInterface

/-!
# Selection for the later tests

This adapts SmoothCover.Route with a smaller terminal threshold than
the threshold for each individual increment, plus a larger admissible
test rank. The argument uses the minimum-rank theorem of Gao–Yu–Zhi.
-/

@[expose] public section
namespace MIPStar.Connes.Refine

open ThomGame.Analysis Cover
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ}
set_option exponentiation.threshold 2048

/-- The minimum-rank witnesses are consumed in the last field. -/
structure History (U : Fin h → UnitaryMatrix d) (n : ℕ) where
  B : CMatrix d
  F : Fin n → CMatrix d
  base : IsStarProjection B
  proj : ∀ i, IsStarProjection (F i)
  mass : (∑ i, (normalizedTrace (F i)).re) ≤ 8 / 3
  energy : matrixCoordinateEnergy U B + ∑ i, matrixCoordinateEnergy U (F i) ≤ 9 * accuracy
  terminal : (normalizedTrace B).re +
    (normalizedTrace (1 - matrixSpectralCut (state B F n) stop)).re ≤ stop
  compression : ∀ i (y : CMatrix d), IsStarProjection y → (normalizedTrace y).re ≤ (19/32) * (normalizedTrace (F i)).re →
    kappa / 512 * (normalizedTrace y).re - 3 * (normalizedTrace
      ((1 - matrixClosedLowSpectralCut (state B F i) (kappa / 512)) * y)).re ≤
        matrixCoordinateEnergy U y

variable [NeZero d] [NeZero h]

/-- Apply the stopping test at γ, where the energy only needs to be O(γ⁴). -/
theorem history_terminal {A : ℝ} (ha : A ≤ stop ^ 4) (U : Fin h → UnitaryMatrix d)
    {R : CMatrix d} (hR : IsStarProjection R)
    (F : Fin n → CMatrix d) (hF : ∀ i, IsStarProjection (F i))
    (hRtrace : matrixTraceReal d (1 - R) ≤ A)
    (he : matrixCoordinateEnergy U (1 - R) + ∑ i, matrixCoordinateEnergy U (F i) ≤ 9 * A)
    (hstop : ¬∃ p, MatrixALTSelectionCandidate U kappa R ((1 - R) + ∑ i, F i) p) :
    (normalizedTrace (1 - R)).re +
      (normalizedTrace (1 - matrixSpectralCut (state (1 - R) F n) stop)).re ≤ stop := by
  have hsum : 0 ≤ ∑ i, F i := Finset.sum_nonneg fun i _ => (hF i).nonneg
  have hS := add_nonneg hR.one_sub.nonneg hsum
  have hsqrt : matrixCoordinateEnergy U (CFC.sqrt ((1 - R) + ∑ i, F i)) ≤ 18 * stop ^ 4 := by
    have h := matrixCoordinateEnergy_selected_sum_sqrt_le U hR F hF
    linarith only [h, he, ha]
  have hb := matrixALT_terminal_coverage U hS hR (le_add_of_nonneg_right hsum)
    kappa_pos kappa_le_one stop_pos.le (by norm_num [stop]) (by norm_num [stop,kappa]) terminal_budget'
    (hRtrace.trans ha) hstop hsqrt
  have hc := matrixTraceReal_mono d (matrix_spectral_complement_le_closedLow hS stop)
  rw [state, matrixExtendFiniteFamily_total]
  simpa only [normalizedTrace_re, matrixTraceReal] using
    (add_le_add (le_refl (matrixTraceReal d (1 - R))) hc).trans hb

/-- The stronger rank condition accommodates the later spectral cut of
a small offending test. Its trace can be nearly 19/32 of that of F. -/
theorem history_of_repair (U : Fin h → UnitaryMatrix d)
    {R : CMatrix d} (hR : IsStarProjection R) (ht : (normalizedTrace (1-R)).re ≤ accuracy)
    (hcorrect : ∀ p, IsStarProjection p → p ≤ R →
      matrixCoordinateEnergy U p ≤ kappa * (normalizedTrace p).re / 64 →
      ∃ F, MatrixProjectionImprovement U kappa accuracy p F) :
    ∃ n, Nonempty (History U n) := by
  have hp := accuracy_pos
  have ha : accuracy ≤ stop^4 := by norm_num [accuracy,stop]
  obtain ⟨n, _, S, P, F, hzero, hge, hsel, hterm, htotal, _, hFt, hFe⟩ :=
    exists_matrixALTSelection_family U kappa_pos kappa_le_one hp.le hR hcorrect
  have hF (i : Fin n) : IsStarProjection (F i) := (hsel i).2.2.1.1
  have hRtrace : matrixTraceReal d (1 - R) ≤ accuracy := by
    simpa only [normalizedTrace_re, matrixTraceReal] using ht
  have he : matrixCoordinateEnergy U (1 - R) + ∑ i, matrixCoordinateEnergy U (F i) ≤ 9 * accuracy := by
    linarith only [matrixCoordinateEnergy_projection_le_trace U hR.one_sub, hRtrace, hFe]
  rw [htotal] at hterm
  have hm : (∑ i, (normalizedTrace (F i)).re) ≤ 8 / 3 := by
    simpa only [normalizedTrace_re, matrixTraceReal] using hFt
  refine ⟨n, ⟨⟨1 - R, F, hR.one_sub, hF, hm, he,
    history_terminal ha U hR F hF hRtrace he hterm, ?_⟩⟩⟩
  intro i y hy hrank
  have hstep : S i = state (1 - R) F i :=
    matrixFiniteTrajectory_partialSum S F hzero (fun i => (hsel i).2.2.2) i i.isLt.le
  have hp0 := matrixProjection_trace_re_pos (hsel i).1.1 (hsel i).1.2.1
  have hr : y.rank < (P i).rank := by
    have hlt : (normalizedTrace y).re < (normalizedTrace (P i)).re := by
      linarith only [hrank, hp0, (hsel i).2.2.1.2.2.2.1]
    rw [matrixProjection_trace_eq_rank hy, matrixProjection_trace_eq_rank (hsel i).1.1] at hlt
    exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr (NeZero.pos d))).mp hlt)
  rw [← hstep]
  simpa only [matrixTraceReal, normalizedTrace_re] using
    matrixALTSelection_compression_expansion U (hR.one_sub.nonneg.trans (hge i))
      hR (hge i) kappa_pos.le kappa_le_one (hsel i).2.1 hy hr

end MIPStar.Connes.Refine
