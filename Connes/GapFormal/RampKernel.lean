import Connes.GapFormal.RampSecond

/-! costramp.tex, before eq:cubickernel. At t=74/5 compare directly
to t=4 using the mixed second moment and a positive factorization. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1200000

variable {x y u : ℝ}

open Bill

/-- Prove positivity of the polynomial comparing the two power kernels (eq:cubickernel). -/
lemma factor (h : 0 ≤ x) (p : x ≤ 1) :
    0 ≤ 432 - 999*x^5 + 592*x^10 - 25*x^37 := by
  have e : 432 - 999*x^5 + 592*x^10 - 25*x^37 =
      (1-x)^3 * (432 + 1296*x + 2592*x^2 + 4320*x^3 + 6480*x^4 + 8073*x^5 +
        9099*x^6 + 9558*x^7 + 9450*x^8 + 8775*x^9 + 8125*x^10 + 7500*x^11 +
        6900*x^12 + 6325*x^13 + 5775*x^14 + 5250*x^15 + 4750*x^16 + 4275*x^17 +
        3825*x^18 + 3400*x^19 + 3000*x^20 + 2625*x^21 + 2275*x^22 + 1950*x^23 +
        1650*x^24 + 1375*x^25 + 1125*x^26 + 900*x^27 + 700*x^28 + 525*x^29 +
        375*x^30 + 250*x^31 + 150*x^32 + 75*x^33 + 25*x^34) := by ring
  rw [e]
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr p) _) (by positivity)

/-- Squared ramp norm uses this divisor (eq:cubickernel). -/
def scale := t^2/(t-1)

/-- The distance normalization is positive (eq:cubickernel). -/
lemma spos : 0 < scale := by norm_num [scale,t]

/-- Integrated square distance in fifth-root coordinates, normalized (eq:cubickernel). -/
def metric (x y : ℝ) := (mixed x x + mixed y y - 2*mixed x y)/scale

/-- The normalized ramp distance is symmetric (eq:cubickernel). -/
lemma commute (x y : ℝ) : metric x y = metric y x := by
  rw [metric,metric,mixed_comm y x,add_comm]

/-- Bound the normalized distance after clearing the larger coordinate (eq:cubickernel). -/
lemma poly (p : 0 ≤ y) (h : y ≤ x) (q : 0 < x) :
    4*x^10*metric x y ≤ (x^10-y^10)^2 := by
  have a := factor (sq_nonneg (y/x)) (pow_le_one₀ (div_nonneg p q.le)
    ((div_le_one q).mpr h))
  have e : (y/x)^10 * x^10 = y^10 := by field_simp
  unfold metric scale t
  rw [same q.le,same p,second p h]
  rw [← e]
  linear_combination x^20 / 592 * a

#print axioms factor
#print axioms poly
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
