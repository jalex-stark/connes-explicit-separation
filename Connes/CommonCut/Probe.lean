module

public import Connes.Aperture.Probe
public import Connes.SixRepair.Rate
public import Connes.Layered.Exclusion
public import Connes.Layered.Dilute
public import Connes.Pulse.Family
public import Connes.Pulse.Rounding
public import Connes.Survey.Candidate
public import Connes.FineCut.Coarea
public import Connes.Refine.Interface
public import Connes.FineCut.Schedule
public import Connes.GyzInterface
public import Connes.Survey.Marker
public import Connes.SmoothCover.Family
public import Connes.Cover.Coverage
public import Connes.Resolve.Inverse
public import Connes.Refine.Variance
public import Connes.Refine.Round
public import Connes.Refine.Mass
public import Connes.CommonCut.First

@[expose] public section
/-!
# The mass and energy of a transported test

Use the narrow first cut to tighten its mass estimate.  The wider
test interval [37/64,157/256] and lower mass 1/9 are compatible
with the leakage bounds in SeedFit. The test uses energy 2⁻⁸⁰
on the diluted tuple, hence 2⁻⁷⁶ on the original tuple.
-/

namespace MIPStar.Connes.CommonCut

open ThomGame.Analysis
open Wide (outside outside_proj)
open Refine (Channel cut_lower cut_scale)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}
variable {γ β ν η ρ : ℝ} {sch : Schedule γ β ν η ρ}
variable {a : Route sch U n} {c : Channel U β} {p Y : CMatrix d}

private theorem cut_majorant {t : ℝ} (hy : 0 ≤ Y) (hy1 : Y ≤ 1) (ht : t ≤ 157/256) :
    Y ≤ (99/256:ℝ) • matrixSpectralCut Y t + (157/256:ℝ) • (1 : CMatrix d) := by
  have he (x : ℝ) (h : x ∈ spectrum ℝ Y) :
      x ≤ 99/256 * spectralStep t x + 157/256 := by
    by_cases hm : t ≤ x
    · rw [spectralStep,ite_eq_left hm]
      linarith only [(CFC.le_one_iff (R := ℝ) Y hy.isSelfAdjoint).mp hy1 x h]
    rw [spectralStep,ite_eq_right hm]
    linarith only [ht,not_le.mp hm]
  have hh := cfc_mono (a := Y) he (Y.finite_real_spectrum.continuousOn _)
    (Y.finite_real_spectrum.continuousOn _)
  rw [cfc_id' ℝ Y hy.isSelfAdjoint,cfc_add_const _ _ Y
    (Y.finite_real_spectrum.continuousOn _) hy.isSelfAdjoint, Algebra.algebraMap_eq_smul_one,
    cfc_const_mul _ _ Y (Y.finite_real_spectrum.continuousOn _)] at hh
  exact hh

private theorem probe [NeZero h] (U : Fin h → UnitaryMatrix d)
    (hp : IsStarProjection p) (hy : 0 ≤ Y) (hy1 : Y ≤ 1)
    (htrace : (normalizedTrace Y).re ≤ (normalizedTrace p).re)
    (hover : 21/32 * (normalizedTrace p).re ≤ (normalizedTrace (p*Y)).re)
    (he : matrixCoordinateEnergy U Y ≤ (1/2:ℝ)^80 * (normalizedTrace p).re) :
    ∃ z, IsStarProjection z ∧ (37/64:ℝ) • z ≤ Y ∧
      1/9 * (normalizedTrace p).re ≤ (normalizedTrace z).re ∧
      matrixCoordinateEnergy U z ≤ (1/2:ℝ)^32 / 9 * (normalizedTrace p).re := by
  obtain ⟨t, ht, h⟩ := exists_matrixFamilySpectralCut_energy_le
    (fun _ : Unit => Y) (fun _ => Matrix.nonneg_iff_posSemidef.mp hy)
    U (37 / 64) (157 / 256) (by norm_num) (by norm_num)
  simp only [Fintype.sum_unique] at h
  have h0 := (Complex.nonneg_iff.mp (normalizedTrace_nonneg p hp.nonneg)).1
  have hz := matrixSpectralCut_isStarProjection hy.isSelfAdjoint.isHermitian t
  have hlo := (smul_le_smul_of_nonneg_right ht.1 hz.nonneg).trans
    (cut_scale hy (lt_of_lt_of_le (by norm_num) ht.1))
  refine ⟨_,hz,hlo,?_,?_⟩
  · have hi := normalizedTrace_mul_re_mono hp.nonneg
      (cut_majorant hy hy1 ht.2)
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, normalizedTrace_add, Complex.add_re,
      normalizedTrace_real_smul, normalizedTrace_real_smul, normalizedTrace_mul_comm p (matrixSpectralCut Y t)] at hi
    have hu := normalizedTrace_mul_re_mono hz.nonneg hp.le_one
    rw [mul_one] at hu
    linarith only [hi,hu,hover,h0]
  refine h.trans ((div_le_iff₀ (by norm_num : (0:ℝ) < 157 / 256 - 37 / 64)).mpr ?_)
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (mul_nonneg (by positivity) h0) (by norm_num), ?_⟩
  refine (mul_le_mul (div_le_div_of_nonneg_right htrace (by norm_num))
    he (matrixCoordinateEnergy_nonneg _ _) (by positivity)).trans ?_
  norm_num
  nlinarith only [sq_nonneg (normalizedTrace p).re]

variable [NeZero d] [NeZero h]

theorem obstruction (b : First a c) (i : Fin n) (p Y : CMatrix d)
    (hp : IsStarProjection p) (hn : p ≠ 0)
    (ht : (normalizedTrace p).re ≤ 17/32 * (normalizedTrace (b.Q i)).re)
    (hy : 0 ≤ Y) (hle : Y ≤ b.Q i) (htrace : (normalizedTrace Y).re ≤ (normalizedTrace p).re)
    (hover : 21/32 * (normalizedTrace p).re ≤ (normalizedTrace (p*c.symm Y)).re) :
    (1/2:ℝ)^80*(normalizedTrace p).re < matrixCoordinateEnergy U (c.symm Y) := by
  by_contra! he
  have hpos := matrixProjection_trace_re_pos hp hn
  have hJ : (normalizedTrace (c.symm Y)).re ≤ (normalizedTrace p).re := by rwa [c.symm_trace]
  obtain ⟨z,hz,hlo,hm,hE⟩ := probe U hp (c.symm_pos hy)
    (c.symm_le_one (hle.trans (b.projQ i).le_one)) hJ hover he
  refine a.exclude i z hz (by linarith only [hm,hpos]) ?_ ?_ ?_ (by linarith only [hm,hE,hpos])
  · have hh := (normalizedTrace_re_mono hlo).trans hJ
    rw [normalizedTrace_real_smul] at hh
    have hl := b.sharp_mass i
    unfold w at hl
    linarith only [hh,ht,hpos,hl]
  · have hh := normalizedTrace_mul_re_mono a.base hlo
    rw [mul_smul_comm,normalizedTrace_real_smul] at hh
    have hi := b.leakB i hy hle
    linarith only [hi,hh,htrace,hm,hpos]
  · have hh := normalizedTrace_mul_re_mono (outside_proj (Cover.state 0 a.F i)).nonneg hlo
    rw [mul_smul_comm,normalizedTrace_real_smul] at hh
    linarith only [hh,b.leakOutside i hy hle,htrace,hm,hpos]

end MIPStar.Connes.CommonCut
