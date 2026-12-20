import Connes.Dinur.BridgeJoin.Move
import Connes.Dinur.BridgePath.Interface

/-! segment.tex, eq:chordprice. Coefficients for a character-square trial at two depths per side. -/
/- Adapted from the draft Dinur/BridgeJoin/Budget.lean. -/
noncomputable section
namespace MIPStar.GapFormal.Affine
open MIPStar.Connes.Dinur MIPStar.Connes.Dinur.BridgeJoin
open MIPStar.Connes.Dinur.BridgePath

/-- All eight fields are squared coefficients before taking norms (eq:chordprice). -/
structure Rates where
  t : ℝ
  r : ℝ
  b : ℝ
  l : ℝ
  tb : ℝ
  tl : ℝ
  rb : ℝ
  rl : ℝ

namespace Rates
variable (c : Rates)

/-- Sum of the two ordinary local change bounds (eq:chordprice). -/
def step := Real.sqrt c.t + Real.sqrt c.b
/-- Comparison cost at two ordinary prefixes (eq:chordprice). -/
def ordinary := cost c.t c.b c.tb
/-- Comparison cost at an ordinary row and the short column (eq:chordprice). -/
def corner := cost c.t c.l c.tl
/-- Cost of the middle change involving a special row (eq:chordprice). -/
def mid := Real.sqrt c.b + Real.sqrt c.rb
/-- Cost of the change involving both special prefixes (eq:chordprice). -/
def special := Real.sqrt c.l + Real.sqrt c.rl

/-- Combined chord bound for the four kinds of cell (eq:chordprice). -/
def chord := chordPrice (Real.sqrt c.r) c.ordinary c.corner c.mid c.special


/-- Closed-trial price after the hybrid and the biased-mask correction (eq:chordprice). -/
def closedPrice (β : ℝ) := (1+4*Real.sqrt 2)*c.ordinary + c.chord/Real.sqrt (1-β)
/-- Terminal price with the final value and mask bias corrections (eq:chordprice). -/
def endPrice (β v : ℝ) := c.step + c.chord*Real.sqrt ((1-v)/(2*(1-β)))

/-- Ratio of nonzero binary vector counts (eq:chordprice). -/
def ratio (a b : ℕ) : ℝ := ((2:ℝ)^a-1)/(2^b-1)
/-- Rank survival lower bound for a binary prefix of length r (eq:chordprice). -/
def survival (r k : ℕ) : ℝ := 1 - ((2:ℝ)^r-1)/2^k

/-- b,c are the question widths, h,j the flag widths, r,l the two output widths, t the ordinary
left depth and u the third right depth (eq:chordprice). -/
def bits (b c h j r l t u : ℕ) : Rates :=
  let g := survival r (b-h) * survival l (c-j)
  let f := fun x y => max (ratio x h) (ratio y j) / g
  ⟨ratio t (b-h),ratio r (b-h),ratio 2 (c-j),ratio u (c-j),f t 2,f t u,f r 2,f r u⟩

#print axioms bits
#print axioms chord
end Rates
end MIPStar.GapFormal.Affine
