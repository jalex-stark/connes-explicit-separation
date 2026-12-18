module

public import Connes.FoldBack.Plain

@[expose] public section
/-! Absorb forward defects against the charges in ATCutCost.Bill and the improved distance in ProbeWindow. -/
namespace MIPStar.Connes.ATCutCost

structure Fits (D g : ℝ) : Prop where
  pos : 0 < g
  small : g ≤ 1/6
  price : 3/2*D^2 + (1/2)^17 + 73728*g ≤ 3/10

theorem combine {x D g k e n a b z r s t v y : ℝ} (f : Fits D g)
    (hl : 3/10*x^2 ≤ v + 8*(s*x) + 42*(t*x) + 3/2*D^2*x^2 + 2^49*k)
    (hv : v ≤ y^2 + 2*(x*r))
    (hy : y^2 ≤ 73728*e + (1/2)^32*x^2 + n)
    (hr : r^2 ≤ a)
    (hs : s^2 ≤ b)
    (ht : t^2 ≤ z) :
    g*x^2 ≤ e + 1/73728*(n + 2^26*a + 2^26*b + 2^26*z + 2^49*k) := by
  have ha := mul_le_mul_of_nonneg_right f.price (sq_nonneg x)
  linarith only [ha,hl,hv,hy,hr,hs,ht,sq_nonneg (2^26*r-x),
    sq_nonneg (2^26*s-4*x),sq_nonneg (2^26*t-21*x),sq_nonneg x]

end MIPStar.Connes.ATCutCost
