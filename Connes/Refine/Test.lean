module

public import Connes.Refine.Round

/-!
# Test a half-rank obstruction by smoothing

If p is a candidate obstruction, one or more applications of the
symmetric channel give a positive contraction Y with the same trace.
A high cut of Y produces the low-energy test z required by the
minimum-rank argument. The entry point test_obstruction only uses
overlap and leakage bounds on Y.
-/

@[expose] public section
namespace MIPStar.Connes.Refine

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}
variable {a : History U n} {p Y Q z : CMatrix d}

theorem half_mass (hp : IsStarProjection p) (hQ : IsStarProjection Q)
    (hr : 2 * p.rank ≤ Q.rank) :
    2 * (normalizedTrace p).re ≤ (normalizedTrace Q).re := by
  rw [matrixProjection_trace_eq_rank hp, matrixProjection_trace_eq_rank hQ, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hr) (Nat.cast_nonneg _)

private theorem local_cut [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d)
    (hy : 0 ≤ Y) (he : matrixCoordinateEnergy U Y ≤ (1/2:ℝ)^84 * (normalizedTrace Y).re) :
    ∃ s ∈ Set.Icc (27 / 32 : ℝ) (7 / 8), matrixCoordinateEnergy U (matrixSpectralCut Y s) ≤
      (1/2:ℝ)^37 * (normalizedTrace Y).re := by
  obtain ⟨s, hs, h⟩ := exists_matrixFamilySpectralCut_energy_le
    (fun _ : Unit => Y) (fun _ => Matrix.nonneg_iff_posSemidef.mp hy)
    U (27 / 32) (7 / 8) (by norm_num) (by norm_num)
  simp only [Fintype.sum_unique] at h
  have ht := (Complex.nonneg_iff.mp (normalizedTrace_nonneg Y hy)).1
  refine ⟨s, hs, h.trans ((div_le_iff₀ (by norm_num : (0:ℝ) < 7 / 8 - 27 / 32)).mpr ?_)⟩
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact mul_nonneg (mul_nonneg (by positivity) ht) (by norm_num)
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  norm_num
  nlinarith only [sq_nonneg (normalizedTrace Y).re]

private theorem test_mass {t : ℝ}
    (hp : IsStarProjection p) (hy : 0 ≤ Y) (hy1 : Y ≤ 1)
    (hover : 15/16 * (normalizedTrace p).re ≤ (normalizedTrace (p * Y)).re)
    (ht : t ∈ Set.Icc (27 / 32 : ℝ) (7 / 8)) :
    1/16 * (normalizedTrace p).re ≤ (normalizedTrace (matrixSpectralCut Y t)).re := by
  have hi := normalizedTrace_mul_re_mono hp.nonneg
    (cut_lower hy hy1 (le_trans (by norm_num) ht.1))
  rw [mul_add, mul_smul_comm, mul_one, normalizedTrace_add, Complex.add_re,
    normalizedTrace_real_smul, normalizedTrace_mul_comm p (matrixSpectralCut Y t)] at hi
  have hz := matrixSpectralCut_isStarProjection hy.isSelfAdjoint.isHermitian t
  have hu := normalizedTrace_mul_re_mono hz.nonneg hp.le_one
  rw [mul_one] at hu
  have hh := mul_le_mul_of_nonneg_right ht.2
    (Complex.nonneg_iff.mp (normalizedTrace_nonneg p hp.nonneg)).1
  linarith only [hi, hu, hh, hover]

private theorem test_small (i : Fin n)
    (hhalf : 2 * (1 - 8 * width) * (normalizedTrace p).re ≤ (normalizedTrace (a.F i)).re)
    (htrace : normalizedTrace Y = normalizedTrace p)
    (hlo : (27/32:ℝ) • z ≤ Y) (hp : IsStarProjection p) :
    (normalizedTrace z).re ≤ 19/32 * (normalizedTrace (a.F i)).re := by
  have he := normalizedTrace_re_mono hlo
  rw [normalizedTrace_real_smul, htrace] at he
  unfold width at hhalf
  linarith only [he,hhalf,(Complex.nonneg_iff.mp (normalizedTrace_nonneg p hp.nonneg)).1]

private theorem test_leak (i : Fin n)
    (hleak : (normalizedTrace ((1 - a.S i) * Y)).re ≤ 4 * width * (normalizedTrace p).re)
    (hlo : (27/32:ℝ) • z ≤ Y) (hz : IsStarProjection z) (hp : IsStarProjection p) :
    (normalizedTrace (a.outside i * z)).re ≤ 2 * ((1/2:ℝ)^34 * (normalizedTrace z).re +
       5 * width * (normalizedTrace p).re) := by
  have he := normalizedTrace_mul_re_mono (a.S_proj i).one_sub.nonneg hlo
  rw [mul_smul_comm, normalizedTrace_real_smul] at he
  have hb := normalizedTrace_mul_re_mono hz.nonneg (a.leakage i)
  rw [normalizedTrace_mul_comm z, mul_smul_comm, normalizedTrace_real_smul, mul_add,
    normalizedTrace_add, Complex.add_re, mul_smul_comm, mul_one, normalizedTrace_real_smul,
    normalizedTrace_mul_comm z] at hb
  linarith only [he,hb,hleak,mul_nonneg width_pos.le
    (Complex.nonneg_iff.mp (normalizedTrace_nonneg p hp.nonneg)).1]

theorem test_obstruction [NeZero d] [NeZero h] (i : Fin n)
    (hp : IsStarProjection p) (hne : p ≠ 0)
    (hhalf : 2 * (1 - 8 * width) * (normalizedTrace p).re ≤ (normalizedTrace (a.F i)).re)
    (hy : 0 ≤ Y) (hy1 : Y ≤ 1) (htrace : normalizedTrace Y = normalizedTrace p)
    (hover : 15/16 * (normalizedTrace p).re ≤ (normalizedTrace (p * Y)).re)
    (hleak : (normalizedTrace ((1 - a.S i) * Y)).re ≤ 4 * width * (normalizedTrace p).re) :
    (1/2:ℝ)^84 * (normalizedTrace p).re < matrixCoordinateEnergy U Y := by
  by_contra! he
  obtain ⟨t,ht,htE⟩ := local_cut U hy (by rwa [htrace])
  rw [htrace] at htE
  have hz := matrixSpectralCut_isStarProjection hy.isSelfAdjoint.isHermitian t
  have hlo := (smul_le_smul_of_nonneg_right ht.1 hz.nonneg).trans
    (cut_scale hy (lt_of_lt_of_le (by norm_num) ht.1))
  have hs := test_small i hhalf htrace hlo hp
  have hl := test_leak i hleak hlo hz hp
  have hm := test_mass hp hy hy1 hover ht
  have hc := a.compression i _ hz hs
  change Cover.kappa / 512 * _ - 3 * (normalizedTrace (a.outside i * _)).re ≤ _ at hc
  unfold Cover.kappa at hc
  unfold width at hl
  linarith only [matrixProjection_trace_re_pos hp hne,htE,hl,hm,hc]

end MIPStar.Connes.Refine
