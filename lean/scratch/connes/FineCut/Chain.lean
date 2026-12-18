module

public import scratch.connes.FineCut.Coarea
public import scratch.connes.FineCut.Schedule

/-!
# Five-step correction away from the exceptional subspace

A step has small relative movement whenever the current energy is
above the desired threshold. Its output energy is at most the old
energy divided by 64. Consequently the remaining movements have
a convergent geometric majorant in Hilbert–Schmidt norm.
-/

@[expose] public section
namespace MIPStar.Connes.FineCut

open AltPort Refine
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} [NeZero h] {U : Fin h → UnitaryMatrix d} {v : ℝ}
variable {c : Channel U v} {p q : CMatrix d}

theorem correct_once (hp : IsStarProjection p) (good : Good c p)
    (j : ℕ) (hj : j < 5) (hq : IsStarProjection q) (hle : q ≤ envelope c p j)
    (he : matrixCoordinateEnergy U q ≤ rate j * (normalizedTrace p).re)
    (h : accuracy * (normalizedTrace p).re ≤ matrixCoordinateEnergy U q) :
    ∃ w, IsStarProjection w ∧ w ≤ envelope c p (j+1) ∧
      matrixCoordinateEnergy U w ≤ rate (j+1) * (normalizedTrace p).re ∧
      matrixCoordinateEnergy U w ≤ matrixCoordinateEnergy U q / 64 ∧
      hsNorm (w-q)^2 ≤ (5*1024)^2 * matrixCoordinateEnergy U q := by
  have h4 := hle.trans (envelope_mono c hp.nonneg (show j ≤ 4 by omega))
  have hy := (c.pos q hq.nonneg).isSelfAdjoint.isHermitian
  obtain ⟨s,hs,hcut⟩ := choose_thirds U hy hq
  have ht := (Complex.nonneg_iff.mp (normalizedTrace_nonneg p hp.nonneg)).1
  have ⟨hd,hw⟩ := improve_once ht h (matrixCoordinateEnergy_nonneg U _)
    (good.small q hq h4) (good.close q hq h4) (matrixCoordinateEnergy_nonneg U _) hcut (sq_nonneg _)
  have ⟨hcontract,hnext⟩ := rate_energy j hj ht h he hw
  exact ⟨_,matrixSpectralCut_isStarProjection hy s,
    envelope_step c hp.nonneg hq.nonneg hle hs.1,hnext,hcontract,
      (matrixSpectralCut_distance_le hy hq s hs).trans hd⟩

variable [NeZero d]

theorem iterate (hp : IsStarProjection p) (good : Good c p) (r j : ℕ) (hr : j+r = 5)
    (hq : IsStarProjection q) (hle : q ≤ envelope c p j)
    (he : matrixCoordinateEnergy U q ≤ rate j * (normalizedTrace p).re) :
    ∃ w, IsStarProjection w ∧ matrixCoordinateEnergy U w ≤ accuracy * (normalizedTrace p).re ∧
      hsNorm (w-q)^2 ≤ (6*1024)^2 * matrixCoordinateEnergy U q := by
  induction r generalizing q j with
  | zero =>
    have hj : j = 5 := by omega
    rw [hj, rate_last] at he
    refine ⟨_,hq,he,?_⟩
    rw [sub_self, (hsNorm_eq_zero_iff _).mpr rfl, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (matrixCoordinateEnergy_nonneg _ _)
  | succ r ih =>
    by_cases h : matrixCoordinateEnergy U q ≤ accuracy * (normalizedTrace p).re
    · refine ⟨_,hq,h,?_⟩
      rw [sub_self, (hsNorm_eq_zero_iff _).mpr rfl, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (sq_nonneg _) (matrixCoordinateEnergy_nonneg _ _)
    obtain ⟨x,hx,hxle,hxe,hxc,hxd⟩ :=
      correct_once hp good j (by omega) hq hle he (le_of_not_ge h)
    obtain ⟨w,hw,hwe,hwd⟩ := ih (j+1) (by omega) hx hxle hxe
    refine ⟨_,hw,hwe,?_⟩
    have hb := sum_distance (matrixCoordinateEnergy_nonneg U q)
      (matrixCoordinateEnergy_nonneg U x) hxc hxd hwd
    have hd := hsNorm_add_le (w-x) (x-q)
    rw [sub_add_sub_cancel] at hd
    have hs := pow_le_pow_left₀ (hsNorm_nonneg _) (hd.trans hb) 2
    rwa [mul_pow,Real.sq_sqrt (matrixCoordinateEnergy_nonneg _ _)] at hs

theorem repair_good (hp : IsStarProjection p) (good : Good c p)
    (he : matrixCoordinateEnergy U p ≤ Cover.kappa * (normalizedTrace p).re / 64) :
    ∃ w, MatrixProjectionImprovement U Cover.kappa accuracy p w := by
  have hi : matrixCoordinateEnergy U p ≤ rate 0 * (normalizedTrace p).re := by
    unfold Cover.kappa at he
    rw [rate]
    linarith only [he]
  obtain ⟨w,hw,hwe,hwd⟩ := iterate hp good 5 0 rfl hp le_rfl hi
  have h0 := (Complex.nonneg_iff.mp (normalizedTrace_nonneg p hp.nonneg)).1
  have hh := abs_le.mp ((matrixProjection_trace_difference_le hw hp).trans hwd)
  refine ⟨_,hw,?_,?_,?_,hwe⟩
  · rwa [show 36 * Cover.kappa⁻¹ = (6*1024:ℝ)^2 by norm_num [Cover.kappa]]
  · unfold Cover.kappa at he
    linarith only [hh.1,he,h0]
  · unfold Cover.kappa at he
    linarith only [hh.2,he,h0]


theorem repair (c : Channel U v) (hv : v ≤ (1/2:ℝ)^372) :
    ∃ R : CMatrix d, IsStarProjection R ∧ (normalizedTrace (1-R)).re ≤ accuracy ∧
      ∀ p, IsStarProjection p → p ≤ R →
        matrixCoordinateEnergy U p ≤ Cover.kappa * (normalizedTrace p).re / 64 →
        ∃ w, MatrixProjectionImprovement U Cover.kappa accuracy p w := by
  obtain ⟨R,hR,ht,hgood⟩ := exclude c hv
  refine ⟨R,hR,ht,?_⟩
  intro p hp hle he
  by_cases hn : p = 0
  · subst p
    refine ⟨0,hp,?_,?_,?_,?_⟩
    · rw [sub_self, (hsNorm_eq_zero_iff _).mpr rfl, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (by norm_num [Cover.kappa]) (matrixCoordinateEnergy_nonneg _ _)
    · simp
    · simp
    · simpa using he
  exact repair_good hp (hgood p hp hn hle) he

theorem make_history (c : Channel U v) (hv : v ≤ (1/2:ℝ)^372) :
    ∃ n, Nonempty (History U n) := by
  obtain ⟨R,hR,ht,hcorrect⟩ := repair c hv
  exact history_of_repair U hR ht hcorrect

end MIPStar.Connes.FineCut
