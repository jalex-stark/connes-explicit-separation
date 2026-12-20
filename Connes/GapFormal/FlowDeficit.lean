import Connes.GapFormal.FlowScalar

/-! Scalar deficit and truncated derivative comparisons, costrest.tex. -/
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


namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

open Penalty
variable {x y r : ℝ}

/-- The truncated derivative charge is bounded by the full charge (sec:inspect). -/
lemma demand_le (x : ℝ) : demand x ≤ toll x := by
  unfold demand
  split
  · exact le_rfl
  next h =>
    rcases le_or_gt x 1 with e|e
    · exfalso
      apply h
      rw [cubic,excess,max_eq_right (sub_nonpos.mpr e)]
      norm_num [baseFee,z]
      have f := sub_nonneg.mpr e
      positivity
    have m : 0 ≤ 3*cubic x + (x-1)*toll x := by
      simp only [cubic,toll,excess,max_eq_left (sub_nonneg.mpr e.le)]
      norm_num [z,lam,baseFee]
      linarith only [sq_nonneg (x-1)]
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr e)
    linarith only [m,h]

/-- The threshold shortfall is nonnegative (sec:inspect). -/
lemma shortfall_nn (x : ℝ) : 0 ≤ shortfall x := le_max_right _ _

/-- Upper quadratic bound for the squared shortfall at a new point (sec:inspect). -/
lemma deficit_upper (x y : ℝ) :
    deficit y ≤ deficit x - 2*shortfall x*(y-x) + (y-x)^2 := by
  simp only [deficit,shortfall]
  rcases le_total (keep-x) 0 with hx|hx <;> rcases le_total (keep-y) 0 with hy|hy
  · rw [max_eq_right hx,max_eq_right hy]
    linarith only [sq_nonneg (y-x)]
  · rw [max_eq_right hx,max_eq_left hy]
    linarith only [mul_nonneg (show 0 ≤ x-keep by linarith)
      (show 0 ≤ x+keep-2*y by linarith)]
  · rw [max_eq_left hx,max_eq_right hy]
    linarith only [sq_nonneg (keep-y)]
  · rw [max_eq_left hx,max_eq_left hy]
    exact le_of_eq (by ring)

/-- Tangent lower bound for the squared shortfall (sec:inspect). -/
lemma deficit_lower (x y : ℝ) :
    deficit x - 2*shortfall x*(y-x) ≤ deficit y := by
  simp only [deficit,shortfall]
  rcases le_total (keep-x) 0 with hx|hx
  · rw [max_eq_right hx]
    linarith only [sq_nonneg (max (keep-y) 0)]
  rw [max_eq_left hx]
  linarith only [sq_nonneg (max (keep-y) 0 - (keep-x)),
    mul_le_mul_of_nonneg_right (le_max_left (keep-y) 0) hx]

#print axioms demand_le
#print axioms deficit_lower
#print axioms deficit_upper
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
