import Connes.GapFormal.TraceLinear

/-! Dinur/paper/costgrove.tex eq:largeractive. A common Young
parameter lets us average the squared alternatives directly. -/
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

/-- Common rational upper bound on the two feedback coefficients (eq:largeractive). -/
def slope : ℝ := 1432/10000000
/-- Rational bound on the line comparison multiplier (eq:largeractive). -/
def limit : ℝ := 72033/100000

/-- The active coefficient fits the common bound (eq:largeractive). -/
lemma slope_B : cutoffB ≤ slope := by
  rw [cutoffB,← le_sub_iff_add_le',sqrt_le_iff,edge,mul_pow,
    sq_sqrt h_pos.le,ratio,sq_sqrt (by norm_num [W.s₀])]
  norm_num [slope,h,W.s₀]

/-- The line comparison fits the rational multiplier (eq:largeractive). -/
lemma line_bound : W.lineCut ≤ limit := by
  have a : √(14/262144) ≤ 7308/1000000 := by rw [sqrt_le_iff]; norm_num
  have b : √(W.s₀/(1-W.s₀)) ≤ 8054/1000000 := by rw [sqrt_le_iff]; norm_num [W.s₀]
  have c : (√2)⁻¹ ≤ 707107/1000000 := by
    rw [← sqrt_inv,sqrt_le_iff]; norm_num
  have d := mul_le_mul (add_le_add (le_refl 1) a) c (by positivity) (by positivity)
  rw [W.lineCut,div_eq_mul_inv (1+_),limit]
  linarith only [d,b]

/-- Replace a feedback coefficient by the common upper bound (eq:largeractive). -/
lemma loosen {x y l t : ℝ} (hl : 0 ≤ l) (hx : 0 ≤ x)
    (ht : t ≤ slope) (a : (1-t)*l ≤ y+t*x) :
    (1-slope)*l ≤ y+slope*x := by
  linarith only [a,mul_le_mul_of_nonneg_right ht hl,mul_le_mul_of_nonneg_right ht hx]

/-- Square the feedback inequality with the fixed quadratic weights (eq:largeractive). -/
lemma widen {x y l : ℝ} (hl : 0 ≤ l)
    (a : (1-slope)*l ≤ y+slope*x) :
    l^2 ≤ (100256/100000)*y^2+(92/10000000)*x^2 := by
  have s := pow_le_pow_left₀
    (mul_nonneg (show 0 ≤ 1-slope by norm_num [slope]) hl) a 2
  unfold slope at s
  linarith only [s,sq_nonneg ((227/100000)*y-(1432/10000000)*x),sq_nonneg x,sq_nonneg y]

#print axioms slope_B
#print axioms line_bound
#print axioms widen
end Bill
end Grove
end MIPStar.GapFormal.ScalePrice
