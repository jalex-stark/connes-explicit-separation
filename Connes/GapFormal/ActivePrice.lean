import Connes.GapFormal.ChargeActive

/-! Dinur/paper/costscaleprice.tex. Combine the two active
alternatives with weights .883 and .117 before applying the feedback. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
open Fee Real
namespace Bill

variable {p v l x : ℝ}

/-- Rational upper bound from mixing the two active estimates (sec:scaleprice). -/
def active (p v x : ℝ) :=
  (8853/10000)*(2*p-2*v)+(61/1000)*(2*p)+(92/10000000)*x

/-- Combine the active and cutoff estimates with weights 883 and 117 per thousand
(sec:scaleprice). -/
lemma active_price (hp : 0 ≤ p) (hv : 0 ≤ 2*p-2*v) (hl : 0 ≤ l) (hx : 0 ≤ x)
    (a : (1-cutoffB)*√l ≤ √(2*p-2*v)+cutoffB*√x)
    (b : (1-W.cutoff)*√l ≤ √2*W.lineCut*√p+W.cutoff*√x) :
    l ≤ active p v x := by
  have A := widen (sqrt_nonneg l) (loosen (sqrt_nonneg l) (sqrt_nonneg x) slope_B a)
  have e : √2*W.lineCut*√p ≤ limit*√(2*p) := by
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (√2),mul_assoc]
    exact mul_le_mul_of_nonneg_right line_bound (by positivity)
  have k : W.cutoff ≤ slope := by norm_num [W.cutoff,slope]
  have B := widen (sqrt_nonneg l) (loosen (sqrt_nonneg l) (sqrt_nonneg x) k
    (b.trans (add_le_add e le_rfl)))
  rw [sq_sqrt hl,sq_sqrt hv,sq_sqrt hx] at A
  rw [sq_sqrt hl,mul_pow,sq_sqrt (by positivity),sq_sqrt hx,limit] at B
  have g := add_le_add (mul_le_mul_of_nonneg_left A (by norm_num : (0:ℝ) ≤ 883/1000))
    (mul_le_mul_of_nonneg_left B (by norm_num : (0:ℝ) ≤ 117/1000))
  unfold active
  linarith only [g,hp,hv]

/-- Linear bound on failure before eliminating prediction error (sec:scaleprice). -/
def upper (p j v l : ℝ) := (7424/100)*(2*p) + (6346/100)*(2*j) +
  (5182/100)*(2*v) + (847/100)*(2*p-2*v) + (4896/100)*l

/-- Eliminate prediction error to obtain the final point and batch prices (sec:scaleprice). -/
theorem feedback {j : ℝ} (hp : 0 ≤ p) (hj : 0 ≤ j)
    (hw : 0 ≤ 2*p-2*v) (a : l ≤ active p v x) (b : x ≤ upper p j v l) :
    x ≤ W.wp*p + W.wj*j := by
  unfold active at a
  unfold upper at b
  norm_num [W.wp,W.wj,W.P₀,W.B₀]
  linarith only [a,b,hp,hj,hw]

#print axioms active_price
#print axioms feedback
end Bill
end Grove
end MIPStar.GapFormal.ScalePrice
