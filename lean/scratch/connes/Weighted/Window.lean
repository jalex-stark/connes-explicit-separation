import scratch.connes.AltPort.MatrixSpectralRounding
import scratch.connes.AltPort.MatrixSpectralRoundingTrace

/-! A two-sided restriction of the scalar coarea argument. Compare
Gao–Yu–Zhi, ThomGame/Analysis/SpectralRestrictedCoarea.lean,
714041680d5a7125d0f475d63241e433fce65713. Pairs entirely above the
window are discarded too. Remaining mass is charged to a coordinate
difference or to squared distance from a comparison projection. -/
namespace MIPStar.Connes.Weighted
open AltPort MeasureTheory Finset Set

noncomputable section

def gate (c x y : ℝ) : ℝ :=
  if (x < 1/3 ∧ y < 1/3) ∨ (2/3 ≤ x ∧ 2/3 ≤ y) then 0 else c

def mismatch (x b : ℝ) := x^2 * (1-b) + (1-x)^2 * b

variable {c x y b s : ℝ}

theorem gate_pos (hc : 0 ≤ c) : 0 ≤ gate c x y := by
  unfold gate
  split <;> first | assumption | rfl

theorem gate_le (hc : 0 ≤ c) : gate c x y ≤ c := by
  unfold gate
  split
  · exact hc
  · rfl

theorem gate_eq (c x y : ℝ) (hs : s ∈ Icc (1/3:ℝ) (2/3)) :
    c * (spectralStep s y - spectralStep s x)^2 =
    gate c x y * (spectralStep s y - spectralStep s x)^2 := by
  unfold gate
  split
  · rename_i h
    rcases h with (⟨hx,hy⟩ | ⟨hx,hy⟩)
    · simp [spectralStep, not_le.mpr (hx.trans_le hs.1), not_le.mpr (hy.trans_le hs.1)]
    · simp [spectralStep, hs.2.trans hx, hs.2.trans hy]
  · rfl

theorem gate_mass (hc : 0 ≤ c) (hb : 0 ≤ b) (hu : b ≤ 1) :
    gate c x y ≤ 36 * (c * (y-x)^2 + c * mismatch x b) := by
  have hm : 0 ≤ mismatch x b :=
    add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu)) (mul_nonneg (sq_nonneg _) hb)
  unfold gate
  split
  · positivity
  · rename_i h
    have p : 1 ≤ 36*((y-x)^2 + mismatch x b) := by
      by_cases l : y-x ≤ -(1/6)
      · nlinarith only [hm,l]
      by_cases u : 1/6 ≤ y-x
      · nlinarith only [hm,u]
      have a : 1/6 ≤ x := by
        by_contra! hh
        exact h (.inl ⟨by linarith,by linarith⟩)
      have e : x ≤ 5/6 := by
        by_contra! hh
        exact h (.inr ⟨by linarith,by linarith⟩)
      have ax : 1 ≤ 36*x^2 := by nlinarith
      have ex : 1 ≤ 36*(1-x)^2 := by nlinarith
      unfold mismatch
      linarith only [mul_le_mul_of_nonneg_right ax (sub_nonneg.mpr hu),
        mul_le_mul_of_nonneg_right ex hb, sq_nonneg (y-x)]
    linarith only [mul_le_mul_of_nonneg_left p hc]

variable {ι : Type} [Fintype ι]

theorem window_coarea (c x y : ι → ℝ) (hc : ∀ i, 0 ≤ c i) {M : ℝ}
    (hm : ∑ i, gate (c i) (x i) (y i) ≤ M) :
    (∫ s in (1/3:ℝ)..(2/3:ℝ), ∑ i, c i * (spectralStep s (y i) - spectralStep s (x i))^2)
      ≤ Real.sqrt (M * ∑ i, c i * (y i-x i)^2) := by
  let w (i : ι) := gate (c i) (x i) (y i)
  have hw (i : ι) : 0 ≤ w i := gate_pos (hc i)
  have hab : (1/3:ℝ) ≤ 2/3 := by norm_num
  have eq : (∫ s in (1/3:ℝ)..(2/3:ℝ), ∑ i,
      c i * (spectralStep s (y i) - spectralStep s (x i))^2) =
      ∫ s in (1/3:ℝ)..(2/3:ℝ), ∑ i, w i * (spectralStep s (y i) - spectralStep s (x i))^2 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact sum_congr rfl fun _ _ => gate_eq _ _ _ hs
  rw [eq]
  apply (weighted_spectralStep_coarea _ _ hab w x y hw).trans
  exact Real.sqrt_le_sqrt (mul_le_mul hm
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (gate_le (hc i)) (sq_nonneg _))
    (sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    ((sum_nonneg fun i _ => hw i).trans hm))

#print axioms gate_mass
#print axioms window_coarea
end
end MIPStar.Connes.Weighted
