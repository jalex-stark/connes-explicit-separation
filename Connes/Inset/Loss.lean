module

public import Connes.Inset.Curve

@[expose] public section
/-!
# Sharp scalar estimates for the stationary average

For a positive height difference the change d in the curve satisfies
2d ≤ (2+d)·drop. The inequality
(1−d/4)(2+d) ≤ 9/4 improves the reverse coefficient to 9/8.
-/
namespace MIPStar.Connes.Inset

open Finset Real
open ConnesDrift (drop drop_nonneg drop_one)
noncomputable section

variable {x y : ℝ}

theorem correct {d z : ℝ} (hd : 0 ≤ d) (hz : (2-z)*d ≤ 2*z) :
    d - d^2/4 ≤ 9/8*z := by
  apply (mul_le_mul_iff_right₀ (show 0 < 2+d by positivity)).mp
  linarith only [hz,mul_nonneg hd (sq_nonneg (d-1))]

theorem local_square (x y c : ℝ) :
    (curve (x-c)-curve (y-c))^2 + 2*(curve (x-c)-curve (y-c)) ≤ 8*drop x y := by
  let d := curve (x-c)-curve (y-c)
  have hl : -2 ≤ d := by unfold d; linarith only [(bounded (x-c)).1,(bounded (y-c)).2]
  have hu : d ≤ 2 := by unfold d; linarith only [(bounded (x-c)).2,(bounded (y-c)).1]
  rcases le_total y x with h|h
  · have hd : 0 ≤ d := sub_nonneg.mpr (curve_mono (sub_le_sub_right h _))
    have h₁ : d ≤ 2*drop x y := by
      linarith only [(compare h c).1,mul_nonneg hd (sub_nonneg.mpr (drop_one x y))]
    linarith only [h₁,mul_le_mul_of_nonneg_left hu hd]
  have hd : d ≤ 0 := sub_nonpos.mpr (curve_mono (sub_le_sub_right h _))
  linarith only [mul_nonpos_of_nonpos_of_nonneg hd
    (show 0 ≤ d+2 by linarith only [hl]),drop_nonneg x y]

theorem local_reverse (x y c : ℝ) :
    drop y x + (curve (x-c)-curve (y-c)) ≤
      9/8*drop x y + (1/2)*curve (x-c)^2 + (1/2)*curve (y-c)^2 := by
  let u := curve (x-c)
  let v := curve (y-c)
  rcases le_total y x with h|h
  · have hz : drop y x = 0 := max_eq_left
      (sub_nonpos.mpr (one_le_exp_iff.mpr (sub_nonneg.mpr h)))
    have hd : 0 ≤ u-v := sub_nonneg.mpr (curve_mono (sub_le_sub_right h _))
    linarith only [hz,correct hd (compare h c).1,sq_nonneg (u+v)]
  have h₁ : v*u ≤ 1/2*u^2+1/2*v^2 := by linarith only [sq_nonneg (u-v)]
  have h₂ := mul_le_mul h₁ (drop_one y x) (drop_nonneg _ _) (by positivity)
  linarith only [h₂,(compare h c).2,drop_nonneg x y]

end
end MIPStar.Connes.Inset
