module

public import Connes.TightCharge.Rate
public import Connes.TightCharge.Hard
public import Connes.Layered.Dilute
public import Connes.TightCharge.One
public import Connes.Survey.Candidate
public import Connes.FineCut.Coarea
public import Connes.Refine.Interface
public import Connes.FineCut.Schedule
public import Connes.GyzInterface

@[expose] public section
/-!
# Four corrections in / near the domain of the original projection

Use the SixRepair recurrence for the diluted tuple with the
upper-half thresholds and the stronger paired-channel coarea. When a correction already meets
the required accuracy we stop, incurring its movement only once.
Otherwise the new energy is at most one sixteenth of the old energy.
-/

namespace MIPStar.Connes.TightCharge

open ThomGame.Analysis Refine
open Layered (dilute energy envelope envelope_step envelope_mono)
open SixRepair (sum_distance)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} [NeZero h] [NeZero d] {U : Fin h → UnitaryMatrix d} {γ ε v η u : ℝ}
variable {c : Channel U v} {p q : CMatrix d}

theorem correct_once (a : Pulse.Profile c) (hp : IsStarProjection p) (hu : 0 < u) (good : Uniform u c p)
    (j : ℕ) (hj : j < 4) (hq : IsStarProjection q) (hle : q ≤ envelope c p j)
    (he : matrixCoordinateEnergy (dilute U) q ≤ rate j * (u * (normalizedTrace p).re))
    (h : (u * (normalizedTrace p).re) ≤ matrixCoordinateEnergy (dilute U) q) :
    ∃ w, IsStarProjection w ∧ w ≤ envelope c p (j+1) ∧
      matrixCoordinateEnergy (dilute U) w ≤ rate (j+1) * (u * (normalizedTrace p).re) ∧
      (matrixCoordinateEnergy (dilute U) w ≤ u * (normalizedTrace p).re ∨
        matrixCoordinateEnergy (dilute U) w ≤ matrixCoordinateEnergy (dilute U) q / 16) ∧
      hsNorm (w-q)^2 ≤ (9/2*1024)^2 * matrixCoordinateEnergy (dilute U) q := by
  have h3 := hle.trans (envelope_mono c hp.nonneg (show j ≤ 3 by omega))
  have hy := (c.pos q hq.nonneg).isSelfAdjoint.isHermitian
  have ht := mul_nonneg hu.le (Complex.nonneg_iff.mp (normalizedTrace_nonneg p hp.nonneg)).1
  rw [energy] at he h
  obtain ⟨s,hs,hd,hw⟩ := one a hq ht h (good.small q hq h3) (good.close q hq h3)
  have ⟨hcontract,hnext⟩ := rate_energy j hj ht he hw
  refine ⟨_,matrixSpectralCut_isStarProjection hy s,
    envelope_step c hp.nonneg hq.nonneg hle hs.1,?_,?_,?_⟩
  · rwa [energy]
  · rwa [energy,energy]
  · rwa [energy]

theorem iterate (a : Pulse.Profile c) (hp : IsStarProjection p) (hu : 0 < u) (good : Uniform u c p) (r j : ℕ) (hr : j+r = 4)
    (hq : IsStarProjection q) (hle : q ≤ envelope c p j)
    (he : matrixCoordinateEnergy (dilute U) q ≤ rate j * (u * (normalizedTrace p).re)) :
    ∃ w, IsStarProjection w ∧ matrixCoordinateEnergy (dilute U) w ≤ (u * (normalizedTrace p).re) ∧
      hsNorm (w-q)^2 ≤ (6*1024)^2 * matrixCoordinateEnergy (dilute U) q := by
  induction r generalizing q j with
  | zero =>
    have hj : j = 4 := by omega
    rw [hj, show rate 4 = 1 from rfl,one_mul] at he
    refine ⟨_,hq,he,?_⟩
    rw [sub_self, (hsNorm_eq_zero_iff _).mpr rfl, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (matrixCoordinateEnergy_nonneg _ _)
  | succ r ih =>
    by_cases h : matrixCoordinateEnergy (dilute U) q ≤ (u * (normalizedTrace p).re)
    · refine ⟨_,hq,h,?_⟩
      rw [sub_self, (hsNorm_eq_zero_iff _).mpr rfl, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (sq_nonneg _) (matrixCoordinateEnergy_nonneg _ _)
    obtain ⟨x,hx,hxle,hxe,hxc,hxd⟩ :=
      correct_once a hp hu good j (by omega) hq hle he (le_of_not_ge h)
    rcases hxc with hdone|hxc
    · exact ⟨_,hx,hdone,hxd.trans (mul_le_mul_of_nonneg_right (by norm_num)
        (matrixCoordinateEnergy_nonneg _ _))⟩
    obtain ⟨w,hw,hwe,hwd⟩ := ih (j+1) (by omega) hx hxle hxe
    refine ⟨_,hw,hwe,?_⟩
    have hb := sum_distance (matrixCoordinateEnergy_nonneg (dilute U) q)
      hxc hxd hwd
    have hd := hsNorm_add_le (w-x) (x-q)
    rw [sub_add_sub_cancel] at hd
    have hs := pow_le_pow_left₀ (hsNorm_nonneg _) (hd.trans hb) 2
    rwa [mul_pow,Real.sq_sqrt (matrixCoordinateEnergy_nonneg _ _)] at hs

set_option exponentiation.threshold 4096

theorem repair_good (a : Pulse.Profile c) (hp : IsStarProjection p) (hu : (1/2)^90 ≤ u) (good : Uniform u c p)
    (he : matrixCoordinateEnergy (dilute U) p ≤ Cover.kappa * (normalizedTrace p).re / 64) :
    ∃ w, MatrixProjectionImprovement (dilute U) Cover.kappa u p w := by
  have hi : matrixCoordinateEnergy (dilute U) p ≤ rate 0 * (u * (normalizedTrace p).re) := by
    unfold Cover.kappa at he
    rw [rate]
    have ht := (Complex.nonneg_iff.mp (normalizedTrace_nonneg p hp.nonneg)).1
    have hv : (1/2:ℝ)^20 / 64 ≤ 20^15 * u :=
      (by norm_num : (1/2:ℝ)^20 / 64 ≤ 20^15 * (1/2)^90).trans
        (mul_le_mul_of_nonneg_left hu (by norm_num))
    exact he.trans (by rw [mul_div_right_comm,← mul_assoc]; exact mul_le_mul_of_nonneg_right hv ht)
  obtain ⟨w,hw,hwe,hwd⟩ := iterate a hp (lt_of_lt_of_le (by norm_num) hu) good 4 0 rfl hp le_rfl hi
  have h0 := (Complex.nonneg_iff.mp (normalizedTrace_nonneg p hp.nonneg)).1
  have hh := abs_le.mp ((matrixProjection_trace_difference_le hw hp).trans hwd)
  refine ⟨_,hw,?_,?_,?_,hwe⟩
  · rwa [show 36 * Cover.kappa⁻¹ = (6*1024:ℝ)^2 by norm_num [Cover.kappa]]
  · unfold Cover.kappa at he
    linarith only [hh.1,he,h0]
  · unfold Cover.kappa at he
    linarith only [hh.2,he,h0]

end MIPStar.Connes.TightCharge
