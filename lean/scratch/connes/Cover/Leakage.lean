module

public import scratch.connes.Cover.Selection
public import scratch.connes.Cover.Operator
public import scratch.connes.AltPort.MatrixProjectionRangeColumn

/-!
# Overlap and half-rank expansion

The rank and order bounds hold simultaneously at every common threshold s ≥ γ.
Testing the low-cut bound on p ≤ Q gives the precise trace loss 2⁻⁸² τ(p).
-/

@[expose] public section
namespace MIPStar.Connes.Cover

open MIPStar.Connes.AltPort
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {s : ℝ}

theorem trace_le_of_compress {p A : CMatrix d} {δ : ℝ} (hp : IsStarProjection p)
    (h : p * A * p ≤ δ • p) :
    matrixTraceReal d (A * p) ≤ δ * matrixTraceReal d p := by
  have hm := normalizedTrace_re_mono h
  rw [normalizedTrace_mul_comm, ← mul_assoc, hp.isIdempotentElem.eq,
    normalizedTrace_mul_comm p, normalizedTrace_real_smul] at hm
  simpa only [normalizedTrace_re, matrixTraceReal] using hm

namespace Selection

variable (a : Selection U n)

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

/-- The first bound of FINITE2 (13) after the cut. -/
theorem square_le (hs : gamma ≤ s) (i : Fin n) :
    a.cut s i * (state a.B a.F i) ^ 2 * a.cut s i ≤ gamma • (1 : CMatrix d) := by
  have hb := cut_sandwich (a.state_nonneg i) (a.difference_nonneg i)
    gamma_pos hs (sq_pos_of_pos gamma_pos)
    (resolvent_sandwich (sq_pos_of_pos gamma_pos) (a.state_nonneg i) (a.extended_proj i))
  rw [gamma_ratio] at hb
  exact hb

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

end Selection
end MIPStar.Connes.Cover
