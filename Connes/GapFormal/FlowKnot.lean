import Connes.GapFormal.FlowCubics

/-! costrest.tex. Two pieces where the second penalty varies
and the terminal cubic is still positive. -/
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


/-- Affine branch of the second penalty before truncating at zero (sec:inspect). -/
def turnAt (s : ℝ) := β-stretch*(β-s)

/-- Compare the excess cubic to the upper branch at the transformed argument (sec:inspect). -/
lemma turn_low (a : 0 ≤ turnAt x) (b : turnAt x ≤ keep) :
    negSide (x-1) ≤ decay * Penalty.high (1-turnAt x) := by
  norm_num [turnAt,stretch,β,keep] at a b
  have l : 0 ≤ x-148/100 := by linarith only [a]
  have r : 0 ≤ 152/100-x := by linarith only [b]
  norm_num [negSide,Penalty.high,Penalty.mid,Penalty.fee,turnAt,lam,z,baseFee,mult,
    θ,decay,stretch,β,keep]
  linarith only [r,mul_nonneg r l,pow_nonneg r 3]

/-- Compare the excess cubic to the middle branch at the transformed argument (sec:inspect). -/
lemma turn_high (h : x ≤ 165/100) :
    negSide (x-1) ≤ decay * Penalty.mid (1-turnAt x) := by
  have r : 0 ≤ 165/100-x := by linarith only [h]
  norm_num [negSide,Penalty.mid,turnAt,lam,z,baseFee,decay,stretch,β]
  linarith only [r,sq_nonneg (x-157/100),mul_nonneg r (sq_nonneg (x-157/100))]

/-- Control the excess by the discounted corrected gain throughout the transition (sec:inspect). -/
lemma turn_cash (a : 0 ≤ turnAt x) (h : x ≤ 165/100) :
    negSide (x-1) ≤ decay * cash (turnAt x) := by
  have e : turnAt x ≤ 1 := by norm_num [turnAt,stretch,β]; linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (cash_low e) decay_pos.le)
  rcases le_total (turnAt x) keep with g|g
  · refine (turn_low a g).trans_eq ?_
    rw [deficit,shortfall,max_eq_left (sub_nonneg.mpr g),Penalty.high]
    ring
  · rw [deficit,shortfall,max_eq_right (sub_nonpos.mpr g)]
    norm_num
    exact turn_high h

#print axioms turn_cash
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
