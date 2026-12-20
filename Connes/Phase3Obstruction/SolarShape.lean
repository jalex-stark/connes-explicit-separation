import Connes.Phase3Obstruction.SolarCompare

/-! On the first two columns of the five-by-five bound, use weight
47 and on the last three use 40. This gives operator norm at most 15. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar
set_option maxHeartbeats 800000
variable {a b c m e s q : ℝ}

theorem columns (h : s^2 = a^2+b^2+c^2+m^2+e^2) :
    (4*a)^2+(4*b)^2+(4*a+4*b+6*c+m+4*e)^2+
      (4*a+4*b+6*m+e+4*c)^2+(4*a+4*b+6*e+c+4*m)^2 ≤ (15*s)^2 := by
  linarith only [h,sq_nonneg (a-b),sq_nonneg (c-m),sq_nonneg (c-e),sq_nonneg (m-e),
    sq_nonneg (40*a-47*c),sq_nonneg (40*a-47*m),sq_nonneg (40*a-47*e),
    sq_nonneg (40*b-47*c),sq_nonneg (40*b-47*m),sq_nonneg (40*b-47*e),
    sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg m,sq_nonneg e]

theorem moved (h : s^2 = a^2+b^2+c^2+m^2+e^2) (hp : 0 ≤ s) (hq : 0 ≤ q) :
    (4*a+16*q)^2+(4*b+16*q)^2+(4*a+4*b+6*c+m+4*e+22*q)^2+
      (4*a+4*b+6*m+e+4*c+12*q)^2+(4*a+4*b+6*e+c+4*m+32*q)^2 ≤ (15*s+47*q)^2 := by
  have t : (328*a+328*b+212*c+222*m+292*e)*s ≤ (15*47*s)*s := by
    linarith only [h,sq_nonneg (640*a-328*s),sq_nonneg (640*b-328*s),
      sq_nonneg (640*c-212*s),sq_nonneg (640*m-222*s),sq_nonneg (640*e-292*s),sq_nonneg s]
  have v : 328*a+328*b+212*c+222*m+292*e ≤ 15*47*s := by
    rcases hp.eq_or_lt with w|w
    · subst s
      have z : a = 0 ∧ b = 0 ∧ c = 0 ∧ m = 0 ∧ e = 0 := by
        repeat' apply And.intro
        all_goals nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg m,sq_nonneg e]
      simp [z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2]
    exact le_of_mul_le_mul_right t w
  linarith only [columns h,mul_le_mul_of_nonneg_right v hq,sq_nonneg q]

#print axioms moved
end MIPStar.Connes.Phase3Obstruction.Solar
