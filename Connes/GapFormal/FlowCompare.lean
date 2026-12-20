import Connes.GapFormal.FlowKnot

/-! costreuse.tex eq:returnscalar in the penalty variable. -/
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


/-- The second penalty vanishes below its first breakpoint (eq:returnscalar). -/
lemma second_zero (a : x ≤ 1) : second x = 0 := by
  have e : 0 ≤ β-x := by norm_num [β]; linarith
  rw [second,max_eq_left e,max_eq_right]
  norm_num [stretch,β]
  linarith only [a]

/-- Cover the cubic on the left using both the immediate and discounted terms (eq:returnscalar). -/
lemma return_left (a : x ≤ 1) :
    cubic x ≤ spend*first x^3+decay*cash (second x) := by
  have e := sub_nonneg.mpr a
  rw [second_zero a,cubic_of_le a,first,max_eq_left e]
  exact return_pos e

/-- Cover the cubic on the right by the discounted term alone (eq:returnscalar). -/
lemma return_right (a : 1 ≤ x) : cubic x ≤ decay * cash (second x) := by
  rcases le_total (165/100) x with h|h
  · exact (return_far h).trans (mul_nonneg decay_pos.le (cash_pos (second_pos x)))
  have e : 0 ≤ β-x := by norm_num [β]; linarith only [h]
  rw [cubic_of_ge a,second,max_eq_left e]
  change negSide (x-1) ≤ decay*cash (max (turnAt x) 0)
  rcases le_total (turnAt x) 0 with c|c
  · rw [max_eq_right c]
    exact return_neg (sub_nonneg.mpr a)
  · rw [max_eq_left c]
    exact turn_cash c h

/-- The two terms together pay for the clipped cubic on the full range (eq:returnscalar). -/
theorem return_scalar (x : ℝ) :
    clipped x ≤ spend*first x^3+decay*cash (second x) := by
  have p := mul_nonneg spend_pos.le (pow_nonneg (first_pos x) 3)
  refine max_le ?_ (add_nonneg p (mul_nonneg decay_pos.le (cash_pos (second_pos x))))
  rcases le_total x 1 with h|h
  · exact return_left h
  · exact (return_right h).trans (le_add_of_nonneg_left p)

#print axioms return_scalar
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
