import Connes.GapFormal.DecodeRanks

/-! costrank.tex eq:signed. A supporting line for the lower branch. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill

variable {b a c G d t w s l x y z e r u v : ℝ}


/-- Sufficient coefficients for one rank comparison (eq:signed). -/
structure Support (G d a c t : ℝ) : Prop where
  gp : 0 ≤ G
  dp : 0 < d
  ap : a < 1
  tp : 0 ≤ t
  tu : t ≤ G
  cost : t - G*a ≤ c*(1-a)
  tang : G-t ≤ d*(1-a)^2
  high : ∀ x, G*x-t ≤ d*(x-a)^2

namespace Support
variable (h : Support G d a c t)
include h

/-- Slope parameter in the lower branch supporting line (eq:signed). -/
def tilt (G t a : ℝ) := (G-t)/(1-a)^2

/-- Control the supporting slope by the quadratic price (eq:signed). -/
lemma tilt_range : 0 ≤ tilt G t a ∧ tilt G t a ≤ d := by
  have p : 0 < (1-a)^2 := sq_pos_of_pos (sub_pos.mpr h.ap)
  exact ⟨div_nonneg (sub_nonneg.mpr h.tu) p.le,(div_le_iff₀ p).mpr h.tang⟩

/-- Minorize the lower branch after multiplying by its denominator (eq:signed). -/
lemma minor (p : b ≤ 1) :
    t-G*b ≤ (1-b)*(c+tilt G t a*(a-b)) := by
  have g : tilt G t a * (1-a)^2 = G-t :=
    div_mul_cancel₀ _ (sq_pos_of_pos (sub_pos.mpr h.ap)).ne'
  have v := mul_nonneg h.tilt_range.1 (sq_nonneg (a-b))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h.ap)
  linarith only [mul_nonneg (sub_nonneg.mpr h.ap.le) v,congrArg (fun r : ℝ => r*(a-b)) g,
    mul_le_mul_of_nonneg_left h.cost (sub_nonneg.mpr p)]

/-- Pay for the supporting line error by two quadratic terms (eq:signed). -/
lemma finish (p : 0 ≤ l) :
    (c+tilt G t a*(a-b))*l ≤ d*(b-a)^2+c*l+d*l^2/4 := by
  have m := mul_nonneg h.dp.le (sq_nonneg (b-a+l/2))
  have z := mul_nonneg h.dp.le (sq_nonneg (b-a))
  have y := mul_nonneg h.dp.le (sq_nonneg l)
  rcases le_total b a with g|g
  · linarith only [m,mul_le_mul_of_nonneg_right h.tilt_range.2
      (mul_nonneg (sub_nonneg.mpr g) p)]
  · linarith only [z,y,mul_nonneg (mul_nonneg h.tilt_range.1 (sub_nonneg.mpr g)) p]

#print axioms minor
#print axioms finish
end Support
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
