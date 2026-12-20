import Connes.GapFormal.FlowReturn

/-! Exact rational cubic comparisons in costreuse.tex eq:returnscalar,
with the retained deduction of costrest.tex. -/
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


/-- Cubic formula in the excess above one (eq:returnscalar). -/
def negSide (v : ℝ) := baseFee+z*v^2/2-(1-z)*(v^3/3+v^3/(6*lam))

/-- Above one the cubic is the excess branch (eq:returnscalar). -/
lemma cubic_of_ge (h : 1 ≤ x) : cubic x = negSide (x-1) := by
  rw [cubic,excess,max_eq_left (sub_nonneg.mpr h),negSide]
  ring

/-- Lower bound the corrected gain at zero (eq:returnscalar). -/
lemma cash_zero : Penalty.high 1 ≤ cash 0 := by
  have e := cash_low (x := 0) (by norm_num)
  simpa [deficit,shortfall,Penalty.high,max_eq_left (by norm_num [keep] : 0 ≤ keep)] using e

/-- Pay for the middle branch by the immediate cubic term and the discounted gain at zero
(eq:returnscalar). -/
lemma return_pos (h : 0 ≤ x) :
    Penalty.mid x ≤ spend*x^3+decay*cash 0 := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left cash_zero decay_pos.le))
  norm_num [Penalty.mid,Penalty.high,Penalty.fee,mult,θ,z,baseFee,keep,spend,decay,stretch]
  linarith only [h,sq_nonneg (x-173/1000),mul_nonneg h (sq_nonneg (x-173/1000))]

/-- Pay for the excess branch near one by the discounted gain at zero (eq:returnscalar). -/
lemma return_neg (h : 0 ≤ x) : negSide x ≤ decay*cash 0 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left cash_zero decay_pos.le)
  norm_num [negSide,lam,Penalty.high,Penalty.mid,Penalty.fee,mult,θ,z,baseFee,keep,decay,stretch]
  linarith only [h,sq_nonneg (x-317/1000),mul_nonneg h (sq_nonneg (x-317/1000))]

/-- The cubic is nonpositive from 1.65 onward (eq:returnscalar). -/
lemma return_far (h : 165/100 ≤ x) : cubic x ≤ 0 := by
  rw [cubic_of_ge (by linarith : 1 ≤ x)]
  norm_num [negSide,z,lam,baseFee]
  have e : 0 ≤ x-165/100 := by linarith
  linarith only [e,sq_nonneg (x-165/100),pow_nonneg e 3]

#print axioms return_pos
#print axioms return_neg
#print axioms return_far
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
