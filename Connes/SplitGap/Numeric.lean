module

public import Connes.FoldBack.Plain

@[expose] public section
/-! Absorb forward defects against the charges in FreshGap.Bill. -/
namespace MIPStar.Connes.SplitGap

structure Fits (D g : ℝ) : Prop where
  pos : 0 < g
  small : g ≤ 1/6
  price : 3/2*D^2 + 1/36 + 73728*g ≤ 3/10

theorem combine {x D g k e n a b z r s t v y : ℝ} (f : Fits D g)
    (hl : 3/10*x^2 ≤ v + 8*(s*x) + 42*(t*x) + 3/2*D^2*x^2 + 2^54*k)
    (hv : v ≤ y^2 + 2*(x*r))
    (hy : y^2 ≤ 73728*e + (1/2)^32*x^2 + n)
    (hr : r^2 ≤ (1/2)^34*x^2 + a)
    (hs : s^2 ≤ (1/2)^34*x^2 + b)
    (ht : t^2 ≤ (1/2)^34*x^2 + z) :
    g*x^2 ≤ e + 1/73728*(n + 2688*a + 5376*b + 18816*z + 2^54*k) := by
  have ha := mul_le_mul_of_nonneg_right f.price (sq_nonneg x)
  linarith only [ha,hl,hv,hy,hr,hs,ht,sq_nonneg (2688*r-x),
    sq_nonneg (1344*s-x),sq_nonneg (896*t-x),sq_nonneg x]

end MIPStar.Connes.SplitGap
