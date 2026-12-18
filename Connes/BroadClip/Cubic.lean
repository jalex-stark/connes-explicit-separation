module

public import Connes.SlopeCut.Matrix

@[expose] public section
/-! A cubic change of variables giving a weighted coarea estimate
over any subinterval of the positive contraction spectrum. -/
namespace MIPStar.Connes.BroadClip
open ThomGame.Analysis Set
open SlopeCut (weight positive)
noncomputable section

variable {x y a b : ℝ}

def curve (x : ℝ) := x^2*(3-2*x)
def slope (x y : ℝ) := 3*(x+y)-2*(x^2+x*y+y^2)

theorem diff (x y : ℝ) : curve y - curve x = (y-x)*slope x y := by
  unfold curve slope
  ring

theorem steep (hx : 0 ≤ x) (hu : x ≤ 1) (hy : 0 ≤ y) (hv : y ≤ 1) :
    (x-y)^2 ≤ slope x y := by
  unfold slope
  linarith only [mul_nonneg hx (sub_nonneg.mpr hu),mul_nonneg hy (sub_nonneg.mpr hv)]

theorem ascending (hx : 0 ≤ x) (hu : x ≤ 1) (hy : 0 ≤ y) (hv : y ≤ 1) (hl : x < y) :
    curve x < curve y := by
  rw [← sub_pos,diff]
  exact mul_pos (sub_pos.mpr hl)
    ((sq_pos_of_ne_zero (sub_ne_zero.mpr hl.ne)).trans_le (steep hx hu hy hv))

theorem cuts (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    spectralStep (curve x) (curve y) = spectralStep x y := by
  have hi : curve x ≤ curve y ↔ x ≤ y := by
    constructor
    · intro hc
      exact le_of_not_gt fun hl => (ascending hy.1 hy.2 hx.1 hx.2 hl).not_ge hc
    intro h
    rcases h.eq_or_lt with h|h
    · exact (congrArg curve h).le
    exact (ascending hx.1 hx.2 hy.1 hy.2 h).le
  simp only [spectralStep,hi]

theorem cost (hx : 0 ≤ x) (hu : x ≤ 1) (hy : 0 ≤ y) (hv : y ≤ 1) :
    (curve y - curve x)^2 ≤ 9/2 * weight x y * (y-x)^2 := by
  have hn := (sq_nonneg _).trans (steep hx hu hy hv)
  have hl : slope x y ≤ 3/2 := by
    unfold slope
    linarith only [sq_nonneg (x+y-1),sq_nonneg (x-y)]
  have hh : slope x y ≤ 3*weight x y := by
    unfold slope weight
    linarith only [sq_nonneg (x-y)]
  rw [diff,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_right hl hn,hh] : slope x y ^ 2 ≤ 9/2*weight x y)
    (sq_nonneg _)

end
end MIPStar.Connes.BroadClip
