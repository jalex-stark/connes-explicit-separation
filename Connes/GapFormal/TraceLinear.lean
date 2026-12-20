import Connes.GapFormal.TraceRates

/-! Dinur/paper/costscaleprice.tex, joint cost. Keep the local
energy in the incidence term before completing the square. -/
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

/-- Linear incidence correction in the two root costs (sec:scaleprice). -/
def wedge (x y : ℝ) := varScale*x + energyScale*y

/-- Combined quadratic expense after the incidence correction (sec:scaleprice). -/
def expense (x y : ℝ) :=
  span*(combined*x^2 + 2*ce*√(2/t)*x*wedge x y + (ce+cv)*(wedge x y)^2)

/-- The incidence correction is nonnegative for nonnegative inputs (sec:scaleprice). -/
lemma wedge_nn {x y : ℝ} (h : 0 ≤ x) (k : 0 ≤ y) : 0 ≤ wedge x y := by
  unfold wedge varScale energyScale
  positivity

/-- Bound the combined expense by the two linear prices on squared costs (sec:scaleprice). -/
lemma linear_cost {x y : ℝ} (h : 0 ≤ x) (k : 0 ≤ y) :
    expense x y ≤ linearD*x^2+linearE*y^2 := by
  have g : √(2/t) ≤ 367608/1000000 := by rw [sqrt_le_iff]; norm_num [t]
  have q := mul_le_mul_of_nonneg_left g
    (mul_nonneg span_pos.le (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ce_pos.le)
      (mul_nonneg h (wedge_nn h k))))
  have s := sq_nonneg ((366/100)*x-y)
  unfold expense
  norm_num [span,combined,ce,cv,mult,z,lam,θ,β,t,wedge,varScale,energyScale,
    linearD,linearE] at q ⊢
  linarith only [q,s,sq_nonneg x,sq_nonneg y]

/-- Deduce the linear trace estimate from the integrated inequality (sec:scaleprice). -/
theorem pay {r v e k : ℝ} (d : 0 ≤ v) (p : 0 ≤ e)
    (bound : gain*(r-e) ≤ (coeff/θ)*k + expense (√(2*v)) (√e)) :
    Paid r v e k := by
  have a := linear_cost (sqrt_nonneg (2*v)) (sqrt_nonneg e)
  rw [sq_sqrt (by positivity),sq_sqrt p] at a
  exact bound.trans (by linarith only [a])

#print axioms linear_cost
#print axioms pay
end Bill
end Grove
end MIPStar.GapFormal.ScalePrice
