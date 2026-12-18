module

public import Connes.FineCut.Trial
public import Connes.Refine.Layer

/-!
# Half-rank obstruction from the compressed test

This version of the Refine.Test argument allows loss of trace at the
intermediate compression. The overlap hypothesis is correspondingly
smaller. We retain explicit constants in the minimum-rank test.
-/

@[expose] public section
namespace MIPStar.Connes.FineCut

open ThomGame.Analysis Refine
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {a : History U n}
variable {c : Channel U beta} {b : First a c} {p Y : CMatrix d}

private theorem probe [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d)
    (hp : IsStarProjection p) (hy : 0 ≤ Y) (hy1 : Y ≤ 1)
    (htrace : (normalizedTrace Y).re ≤ (normalizedTrace p).re)
    (hover : 29/32 * (normalizedTrace p).re ≤ (normalizedTrace (p*Y)).re)
    (he : matrixCoordinateEnergy U Y ≤ (1/2:ℝ)^84 * (normalizedTrace p).re) :
    ∃ z, IsStarProjection z ∧ (27/32:ℝ) • z ≤ Y ∧
      1/32 * (normalizedTrace p).re ≤ (normalizedTrace z).re ∧
      matrixCoordinateEnergy U z ≤ (1/2:ℝ)^37 * (normalizedTrace p).re := by
  obtain ⟨t, ht, h⟩ := exists_matrixFamilySpectralCut_energy_le
    (fun _ : Unit => Y) (fun _ => Matrix.nonneg_iff_posSemidef.mp hy)
    U (27 / 32) (7 / 8) (by norm_num) (by norm_num)
  simp only [Fintype.sum_unique] at h
  have h0 := (Complex.nonneg_iff.mp (normalizedTrace_nonneg p hp.nonneg)).1
  have hz := matrixSpectralCut_isStarProjection hy.isSelfAdjoint.isHermitian t
  have hlo := (smul_le_smul_of_nonneg_right ht.1 hz.nonneg).trans
    (cut_scale hy (lt_of_lt_of_le (by norm_num) ht.1))
  refine ⟨_,hz,hlo,?_,?_⟩
  · have hi := normalizedTrace_mul_re_mono hp.nonneg
      (cut_lower hy hy1 (le_trans (by norm_num) ht.1))
    rw [mul_add, mul_smul_comm, mul_one, normalizedTrace_add, Complex.add_re,
      normalizedTrace_real_smul, normalizedTrace_mul_comm p (matrixSpectralCut Y t)] at hi
    have hu := normalizedTrace_mul_re_mono hz.nonneg hp.le_one
    rw [mul_one] at hu
    linarith only [hi,hu,hover,mul_le_mul_of_nonneg_right ht.2 h0]
  refine h.trans ((div_le_iff₀ (by norm_num : (0:ℝ) < 7 / 8 - 27 / 32)).mpr ?_)
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (mul_nonneg (by positivity) h0) (by norm_num), ?_⟩
  refine (mul_le_mul (div_le_div_of_nonneg_right htrace (by norm_num))
    he (matrixCoordinateEnergy_nonneg _ _) (by positivity)).trans ?_
  norm_num
  nlinarith only [sq_nonneg (normalizedTrace p).re]

theorem obstruction [NeZero d] [NeZero h] (i : Fin n) (hp : IsStarProjection p) (hn : p ≠ 0)
    (hhalf : 999/500 * (normalizedTrace p).re ≤ (normalizedTrace (a.F i)).re)
    (hy : 0 ≤ Y) (hy1 : Y ≤ 1)
    (htrace : (normalizedTrace Y).re ≤ (normalizedTrace p).re)
    (hover : 29/32 * (normalizedTrace p).re ≤ (normalizedTrace (p * Y)).re)
    (hleak : (normalizedTrace ((1 - a.S i) * Y)).re ≤ 2 * width * (normalizedTrace p).re) :
    (1/2:ℝ)^84 * (normalizedTrace p).re < matrixCoordinateEnergy U Y := by
  by_contra! he
  have hp0 := matrixProjection_trace_re_pos hp hn
  obtain ⟨z,hz,hlo,hm,hE⟩ := probe U hp hy hy1 htrace hover he
  have hs : (normalizedTrace z).re ≤ 19/32 * (normalizedTrace (a.F i)).re := by
    have hh := (normalizedTrace_re_mono hlo).trans htrace
    rw [normalizedTrace_real_smul] at hh
    linarith only [hh,hhalf,hp0]
  have hh := normalizedTrace_mul_re_mono (a.S_proj i).one_sub.nonneg hlo
  rw [mul_smul_comm, normalizedTrace_real_smul] at hh
  have hb := normalizedTrace_mul_re_mono hz.nonneg (a.leakage i)
  rw [normalizedTrace_mul_comm z, mul_smul_comm, normalizedTrace_real_smul, mul_add,
    normalizedTrace_add, Complex.add_re, mul_smul_comm, mul_one, normalizedTrace_real_smul,
    normalizedTrace_mul_comm z] at hb
  have hc := a.compression i _ hz hs
  change Cover.kappa / 512 * _ - 3 * (normalizedTrace (a.outside i * _)).re ≤ _ at hc
  unfold Cover.kappa at hc
  unfold width at hleak
  linarith only [hp0,hE,hleak,hm,hc,hh,hb]

theorem Second.test [NeZero d] [NeZero h] (e : Second b) (i : Fin n)
    (hp : IsStarProjection p) (hn : p ≠ 0) (hle : p ≤ e.Q i) (hr : 2*p.rank ≤ (e.Q i).rank) :
    (normalizedTrace p).re / 32 ≤ c.variance p + 2^84 * matrixCoordinateEnergy U (b.trial i p) := by
  by_cases hv : (normalizedTrace p).re / 32 ≤ c.variance p
  · exact hv.trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (matrixCoordinateEnergy_nonneg _ _)))
  have h0 := matrixProjection_trace_re_pos hp hn
  have hh : 999/500 * (normalizedTrace p).re ≤ (normalizedTrace (a.F i)).re := by
    have hm := mul_le_mul_of_nonneg_left (half_mass hp (e.proj i) hr) margin_edge.le
    have ht := mul_le_mul_of_nonneg_left (hm.trans (e.mass i)) edge_pos.le
    have hb := ht.trans (b.mass i)
    unfold margin width at hb
    linarith only [hb,h0]
  have hs := e.trial_overlap i hp hle
  unfold margin at hs
  have he := obstruction i hp hn hh (b.trial_pos i hp.nonneg) (b.trial_le i hp.le_one)
    (b.trial_trace i hp.nonneg) (by linarith only [h0,hs,not_le.mp hv]) (b.trial_leak i hp.nonneg)
  linarith only [he,c.variance_nonneg hp,h0]

end MIPStar.Connes.FineCut
