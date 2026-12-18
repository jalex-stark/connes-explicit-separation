module

public import Connes.Pulse.Active

@[expose] public section
/-!
# Reparametrize the spectral threshold

Over the interval [1−2m,1−m/8] choose the threshold with density
proportional to √(1−x). The comparison with the old cut follows
from the sharp scalar slope control for the 3/2 power.
-/
namespace MIPStar.Connes.SlopeCut
open ThomGame.Analysis Set
noncomputable section

variable {m x y : ℝ}

def curve (x : ℝ) := -(Real.sqrt (1-x))^3

def weight (x y : ℝ) := (y-x)^2 + ((x-x*x)+(y-y*y))

theorem monotone (hx : x ≤ 1) (_hy : y ≤ 1) :
    curve x ≤ curve y ↔ x ≤ y := by
  unfold curve
  rw [neg_le_neg_iff,pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (by decide : (3:ℕ) ≠ 0),Real.sqrt_le_sqrt_iff (sub_nonneg.mpr hx)]
  constructor <;> intro h <;> linarith only [h]

theorem cuts (hx : x ≤ 1) (hy : y ≤ 1) :
    spectralStep (curve x) (curve y) = spectralStep x y := by
  simp only [spectralStep,monotone hx hy]

theorem increasing (hm : 0 < m) : curve (1-2*m) < curve (1-m/8) := by
  rw [lt_iff_not_ge,monotone (by linarith only [hm]) (by linarith only [hm])]
  linarith only [hm]

theorem hits (hm : 0 < m) {s : ℝ}
    (hs : s ∈ Icc (curve (1-2*m)) (curve (1-m/8))) :
    ∃ t ∈ Icc (1-2*m) (1-m/8), curve t = s := by
  have hc : Continuous curve := by unfold curve; fun_prop
  exact intermediate_value_Icc (by linarith only [hm] : 1-2*m ≤ 1-m/8) hc.continuousOn hs

theorem width (hm : 0 < m) :
    6 * m^3 * (9/7) ≤ (curve (1-m/8)-curve (1-2*m))^2 := by
  have eq : Real.sqrt (m/8) = Real.sqrt (2*m)/4 := by
    rw [show m/8 = 2*m/16 by ring,Real.sqrt_div (by positivity)]
    rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [curve,curve,sub_sub_cancel,sub_sub_cancel,eq]
  have h := congrArg (fun x : ℝ => x^3) (Real.sq_sqrt (show 0 ≤ 2*m by positivity))
  dsimp at h
  linarith only [h,pow_nonneg hm.le 3]

private theorem cubic (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u^3-v^3)^2 ≤ 9/8 * (u^2+v^2)*(u^2-v^2)^2 := by
  have h : 0 ≤ (u-v)^4*(u^2+4*u*v+v^2) := by positivity
  linarith only [h]

theorem slope (hx : x ≤ 1) (hy : y ≤ 1) :
    (curve y - curve x)^2 ≤ 9/8 * ((1-x)+(1-y)) * (y-x)^2 := by
  have hc := cubic _ _ (Real.sqrt_nonneg (1-x)) (Real.sqrt_nonneg (1-y))
  rw [Real.sq_sqrt (sub_nonneg.mpr hx),Real.sq_sqrt (sub_nonneg.mpr hy)] at hc
  unfold curve
  linarith only [hc]

theorem active (hx : x ≤ 1) (hy : y ≤ 1)
    (h : 15/16 ≤ x ∨ 15/16 ≤ y) :
    (curve y-curve x)^2 ≤ 9/7 * weight x y * (y-x)^2 := by
  refine (slope hx hy).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  unfold weight
  rcases h with h|h
  · linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy),hx]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx),hy]

theorem positive (hx : 0 ≤ x) (hu : x ≤ 1) (hy : 0 ≤ y) (hv : y ≤ 1) : 0 ≤ weight x y :=
  add_nonneg (sq_nonneg _) (add_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right hx hu))
    (sub_nonneg.mpr (mul_le_of_le_one_right hy hv)))

end
end MIPStar.Connes.SlopeCut
