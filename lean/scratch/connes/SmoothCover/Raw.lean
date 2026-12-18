module

public import scratch.connes.SmoothCover.Route

/-!
# Resolvent increments and the original rounding procedure

Here the geometric estimates of Cover.Leakage and Cover.Coverage are
retained, with the precision parameter removed from the trajectory.
-/

@[expose] public section
namespace MIPStar.Connes.SmoothCover.Route

open AltPort Cover
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {s : ℝ}
variable (a : Route U n)

noncomputable abbrev extended : ℕ → CMatrix d := matrixExtendFiniteFamily a.F
noncomputable abbrev difference : ℕ → CMatrix d :=
  matrixResolventDifferenceFamily (gamma ^ 2) a.B a.extended
noncomputable abbrev cut (s : ℝ) (i : Fin n) : CMatrix d :=
  matrixResolventSpectralProjection (gamma ^ 2) a.B a.extended s i

theorem extended_proj : ∀ i, IsStarProjection (a.extended i) :=
  matrixExtendFiniteFamily_projection a.F a.proj

theorem extended_mass :
    (∑ i ∈ Finset.range n, (normalizedTrace (a.extended i)).re) ≤ 3 := by
  rw [extended, matrixExtendFiniteFamily_sum a.F (fun X => (normalizedTrace X).re)]
  simpa only [normalizedTrace_re, matrixTraceReal] using a.mass.trans (by norm_num : (8 : ℝ) / 3 ≤ 3)

theorem state_nonneg (i : ℕ) : 0 ≤ state a.B a.F i :=
  matrixProjectionPartialSum_nonneg a.base.nonneg a.extended a.extended_proj i

theorem difference_nonneg (i : ℕ) : 0 ≤ a.difference i :=
  matrixResolventDifferenceFamily_nonneg (sq_pos_of_pos gamma_pos)
    a.base.nonneg a.extended a.extended_proj i

theorem difference_sum_le : (∑ i : Fin n, a.difference i) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  exact matrixResolventDifferenceFamily_sum_le_one (sq_pos_of_pos gamma_pos)
    a.base.nonneg a.extended a.extended_proj n

theorem cut_proj (s : ℝ) (i : Fin n) : IsStarProjection (a.cut s i) :=
  matrixResolventSpectralProjection_isStarProjection (sq_pos_of_pos gamma_pos)
    a.base.nonneg a.extended a.extended_proj s i

theorem cut_rank (hs : gamma ≤ s) (i : Fin n) : (a.cut s i).rank ≤ (a.F i).rank := by
  have hb := matrixResolventSpectralProjection_rank_le (sq_pos_of_pos gamma_pos)
    a.base.nonneg a.extended a.extended_proj (gamma_pos.trans_le hs) i
  rw [extended, matrixExtendFiniteFamily_apply] at hb
  exact hb

theorem sum_rank [NeZero d] (hs : gamma ≤ s) :
    (∑ i, (a.cut s i).rank) ≤ 3 * d := by
  have hF := matrixProjectionSumIndex_card_le_three a.proj (a.mass.trans (by norm_num))
  rw [matrixProjectionSumIndex_card] at hF
  exact (Finset.sum_le_sum (fun i _ => a.cut_rank hs i)).trans hF

theorem sum_le (hs : gamma ≤ s) :
    (∑ i, a.cut s i) ≤ gamma⁻¹ • (1 : CMatrix d) := by
  calc
    _ ≤ ∑ i : Fin n, gamma⁻¹ • a.difference i :=
      Finset.sum_le_sum fun i _ => spectral_cut_le (a.difference_nonneg i) gamma_pos hs
    _ ≤ _ := by
      rw [← Finset.smul_sum]
      exact smul_le_smul_of_nonneg_left a.difference_sum_le (inv_nonneg.mpr gamma_pos.le)

private theorem gamma_ratio : gamma⁻¹ * gamma ^ 2 = gamma := by
  rw [sq, ← mul_assoc, inv_mul_cancel₀ gamma_pos.ne', one_mul]

/-- FINITE2 (13) on any subprojection, including Q itself. -/
theorem leakage (hs : gamma ≤ s) (i : Fin n) {p : CMatrix d}
    (hp : IsStarProjection p) (hle : p ≤ a.cut s i) :
    p * (1 - matrixClosedLowSpectralCut (state a.B a.F i) (kappa / 512)) * p ≤
      (1 / 2 : ℝ) ^ 82 • p := by
  have ht : 0 < kappa / 512 := div_pos kappa_pos (by norm_num)
  have hb := low_cut_leakage (a.state_nonneg i) (a.extended_proj i) gamma_pos hs
    (sq_pos_of_pos gamma_pos) ht rfl hp hle
  rw [gamma_ratio, operator_leakage_budget] at hb
  exact hb

/-- Half-rank expansion on the original overlapping projections. -/
theorem expansion (hs : gamma ≤ s) (i : Fin n) (p : CMatrix d)
    (hp : IsStarProjection p) (hle : p ≤ a.cut s i) (hr : 2 * p.rank ≤ (a.cut s i).rank) :
    (1 / 2 : ℝ) ^ 30 * (normalizedTrace p).re ≤ matrixCoordinateEnergy U p := by
  have hc := a.compression i p hp (hr.trans (a.cut_rank hs i))
  have ht := trace_le_of_compress hp (a.leakage hs i hp hle)
  have hδ := mul_le_mul_of_nonneg_right expansion_budget (matrixTraceReal_nonneg d hp.nonneg)
  have he : (normalizedTrace p).re = matrixTraceReal d p := by
    simp only [normalizedTrace_re, matrixTraceReal]
  rw [he]
  linarith only [hc, ht, hδ]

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

theorem difference_energy [NeZero d] {A : ℝ}
    (e : matrixCoordinateEnergy U a.B + ∑ i, matrixCoordinateEnergy U (a.F i) ≤ 9 * A) :
    (∑ i : Fin n, matrixCoordinateEnergy U (a.difference i)) ≤ 40 / gamma^2 * (9 * A) := by
  have h := energy_bound (sq_pos_of_pos gamma_pos) a.base a.extended a.extended_proj U n
  rw [extended, matrixExtendFiniteFamily_sum a.F (matrixCoordinateEnergy U)] at h
  exact h.trans (mul_le_mul_of_nonneg_left e (by positivity))

theorem first_cover [NeZero d] [NeZero h]
    (hd : (∑ i : Fin n, matrixCoordinateEnergy U (a.difference i)) ≤ (1/2:ℝ)^1862) :
    Nonempty (OverlapCover U n) := by
  obtain ⟨s, hs, he⟩ := exists_matrixResolventRounding_energy_le gamma_pos a.base
    a.extended a.extended_proj n U
  have hc : (normalizedTrace (1 - ∑ i, a.cut s i : CMatrix d)⁺).re ≤ 9 * gamma :=
    (a.coverage hs).trans (by linarith only [gamma_pos])
  exact ⟨⟨a.cut s, a.cut_proj s, a.sum_rank hs.1, he.trans (round_budget hd), hc,
    a.sum_le hs.1, a.expansion hs.1⟩⟩

end MIPStar.Connes.SmoothCover.Route
