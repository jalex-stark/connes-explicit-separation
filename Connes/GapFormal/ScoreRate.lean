import Connes.GapFormal.SortedResult

/-! costscore.tex eq:score at the Scale Price constants. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage


namespace Score
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator

open Real
variable {x y c t v : ℝ}


/-- The exact degree and incidence losses (eq:score). -/
def edge := 1 - Grove.h - W.s₀
/-- Denominator in the discounted success gain (eq:score). -/
def den (v : ℝ) := 1-α*v^2
/-- Gain contributed by a predicted label of the specified quality (eq:score). -/
def gain (v : ℝ) := (2*v-1)/den v
/-- Slope of the supporting line for the discounted gain (eq:score). -/
def slope (v : ℝ) := (2+2*α*v*gain v)/den v

/-- The success price is positive (eq:score). -/
lemma k_pos : 0 < κ₀ := by norm_num [κ₀]

/-- The discounted gain denominator is positive in the test range (eq:score). -/
lemma den_pos (p : 1/2 ≤ v) (q : v ≤ 1) : 0 < den v := by
  have f : v^2 ≤ 1 := by nlinarith only [p,q]
  unfold den
  linarith only [alpha_lt,mul_le_mul_of_nonneg_left f alpha_pos.le]

/-- The gain is nonnegative from the fallback threshold onward (eq:score). -/
lemma gain_nn (p : 1/2 ≤ v) (q : v ≤ 1) : 0 ≤ gain v :=
  div_nonneg (by linarith only [p]) (den_pos p q).le

/-- The supporting line has nonnegative slope (eq:score). -/
lemma slope_nn (p : 1/2 ≤ v) (q : v ≤ 1) : 0 ≤ slope v := by
  have c := gain_nn p q
  have h := alpha_pos
  have w : 0 < v := by linarith only [p]
  exact div_nonneg (by positivity) (den_pos p q).le

/-- A shifted quadratic certificate for the quartic margin (eq:score). -/
theorem rate (p : 0 ≤ t) (q : t ≤ 1/2) :
    θ ≤ 2*t*(edge-t)+θ*κ₀*gain (1-t) := by
  rw [gain,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ (den_pos
    (by linarith only [q]) (by linarith only [p]))]
  have g := sq_nonneg (t-43259/1000000)
  have h := mul_nonneg g (sub_nonneg.mpr q)
  have j := mul_nonneg h (sub_nonneg.mpr q)
  unfold edge θ κ₀ Grove.h W.s₀ den α ν Fee.d β lam
  linarith only [p,g,h,j]

#print axioms rate
end Score
end Grove
end MIPStar.GapFormal.ScalePrice
