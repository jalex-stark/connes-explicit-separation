import Connes.GapFormal.FlowContinuity

/-! costreuse.tex and costrest.tex. Quadratic remainders with knots.
These estimates hold across all spectral crossings. -/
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

/-- Bound the remainder of the cubed excess on a bounded interval (sec:reuse). -/
lemma excess_cube (p : 0 ≤ r) (a : x ≤ r) (b : y ≤ r) :
    excess y ^ 3 ≤ excess x ^ 3 + 3 * excess x ^ 2 * (y-x) + 3*r*(y-x)^2 := by
  unfold excess
  rcases le_total (x-1) 0 with hx|hx <;> rcases le_total (y-1) 0 with hy|hy
  · rw [max_eq_right hx,max_eq_right hy]
    linarith only [mul_nonneg p (sq_nonneg (y-x))]
  · rw [max_eq_right hx,max_eq_left hy]
    have c : (y-1)*(y-1)^2 ≤ r*(y-x)^2 := by gcongr <;> linarith
    linarith only [c,mul_nonneg p (sq_nonneg (y-x))]
  · rw [max_eq_left hx,max_eq_right hy]
    have c : (x-1)*(x-1)*(x-y) ≤ r*(x-y)*(x-y) := by gcongr <;> linarith
    linarith only [c,pow_nonneg hx 3]
  · rw [max_eq_left hx,max_eq_left hy]
    linarith only [mul_nonneg (show 0 ≤ 3*r-y-2*x+3 by linarith) (sq_nonneg (y-x))]

/-- Obtain a one-sided quadratic remainder for the cubic reward (sec:reuse). -/
lemma cubic_lower (p : 0 ≤ r) (a : x ≤ r) (b : y ≤ r) :
    cubic x - toll x*(y-x) - r*(y-x)^2 ≤ cubic y := by
  have e := excess_cube p a b
  have m := mul_nonneg (show 0 ≤ 3*r-y-2*x by linarith) (sq_nonneg (y-x))
  unfold cubic toll
  norm_num [z,lam]
  linarith only [m,e,sq_nonneg (y-x),mul_nonneg p (sq_nonneg (y-x))]

/-- Extend the lower comparison across zeros of the clipped cubic (sec:reuse). -/
lemma clipped_lower (p : 0 ≤ r) (a : x ≤ r) (b : y ≤ r) :
    clipped x - demand x*(y-x) - r*(y-x)^2 ≤ clipped y := by
  rw [clipped,demand]
  split
  · next h => rw [max_eq_left h]; exact (cubic_lower p a b).trans (le_max_left _ _)
  · next h =>
      rw [max_eq_right (le_of_not_ge h),zero_mul,sub_zero]
      exact (sub_le_self _ (mul_nonneg p (sq_nonneg _))).trans (le_max_right _ _)

#print axioms clipped_lower
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
