import Connes.GapFormal.FlowCompare

/-! costrest.tex. Recover the actual Penalty.retained reward at the initial penalty. -/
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


/-- Width of the lower quadratic branch is positive (sec:inspect). -/
lemma side_pos : 0 < sideFee := by norm_num [sideFee,z,lam]

/-- The lower branch is at most the base fee on its active interval (sec:inspect). -/
lemma low_bound (a : -sideFee ≤ x) (h : x ≤ 0) : Penalty.low x ≤ baseFee := by
  have b : 0 ≤ 1+x/sideFee := by
    have r : -1 ≤ x/sideFee := (le_div_iff₀ side_pos).mpr (by simpa using a)
    linarith only [r]
  have e : 1+x/sideFee ≤ 1 := add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg h side_pos.le)
  rw [Penalty.low]
  exact mul_le_of_le_one_right (by norm_num [baseFee]) (by nlinarith)

/-- The excess branch covers the base fee near its starting point (sec:inspect). -/
lemma neg_base (b : x ≤ sideFee) : baseFee ≤ negSide x := by
  norm_num [sideFee,lam,z] at b
  have e := mul_le_mul_of_nonneg_right b (sq_nonneg x)
  norm_num [negSide,z,lam]
  linarith only [e]

/-- Compare the retained penalty with corrected gain above the unit threshold (sec:inspect). -/
lemma retained_right (a : 1 ≤ x) : Penalty.retained (1-x) ≤ cash x := by
  rw [Penalty.retained]
  split
  · exact cash_pos (by linarith)
  next h =>
    rw [if_pos (by linarith : 1-x ≤ 0)]
    refine (low_bound (by linarith) (by linarith)).trans ?_
    have m : keep ≤ x := by norm_num [keep]; linarith
    rw [cash,deficit,shortfall,max_eq_right (sub_nonpos.mpr m),clipped,cubic_of_ge a]
    norm_num
    exact Or.inl (neg_base (x := x-1) (by linarith))

/-- The corrected gain covers the retained penalty at the initial argument (sec:inspect). -/
lemma retained_le (x : ℝ) : Penalty.retained (1-x) ≤ cash x := by
  rcases le_or_gt 1 x with e|e
  · exact retained_right e
  apply le_trans _ (cash_low e.le)
  rw [Penalty.retained,if_neg (by linarith [side_pos] : ¬1-x ≤ -sideFee),
    if_neg (by linarith : ¬1-x ≤ 0),deficit,shortfall]
  split
  · next g => rw [max_eq_right (by linarith : keep-x ≤ 0)]; norm_num
  · next g => rw [max_eq_left (by linarith : 0 ≤ keep-x),Penalty.high]; exact le_of_eq (by ring)

#print axioms retained_le
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
