import Connes.GapFormal.RawRise

/-! costreuse.tex. Cash reserve at insertion weight 1.65. -/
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
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator


variable {x y r : ℝ}

/-- Clipped gain after the higher raw deficit price (sec:reuse). -/
def billCash (s : ℝ) := clipped s-billFee*deficit s
/-- The raw deficit price is positive (sec:reuse). -/
lemma billFee_pos : 0 < billFee := by norm_num [billFee,big,θ]
/-- Bound the adjusted gain below by the corrected middle branch (sec:reuse). -/
lemma billCash_low (h : x ≤ 1) : Penalty.mid (1-x)-billFee*deficit x ≤ billCash x := by
  rw [billCash,clipped,cubic_of_le h]
  gcongr
  exact le_max_left _ _

/-- The adjusted raw gain is nonnegative (sec:reuse). -/
lemma billCash_pos (h : 0 ≤ x) : 0 ≤ billCash x := by
  rcases le_total keep x with g|g
  · simp only [billCash,deficit,shortfall,max_eq_right (sub_nonpos.mpr g)]
    norm_num
    exact le_max_right _ _
  have a : 1-keep ≤ 1-x := by linarith
  have b : 0 ≤ 1-keep := by norm_num [keep]
  have e : 0 ≤ keep-x := by linarith
  have m : Penalty.mid (1-keep) ≤ Penalty.mid (1-x) := by
    have z1 : 0 ≤ z := by norm_num [z]
    have z2 : 0 ≤ 1-z := by norm_num [z]
    unfold Penalty.mid
    gcongr
  apply le_trans _ (billCash_low (show x ≤ 1 by linarith))
  rw [sub_nonneg,deficit,shortfall,max_eq_left e]
  refine le_trans ?_ ((show billFee*keep^2 ≤ Penalty.mid (1-keep) by
    norm_num [billFee,big,θ,keep,Penalty.mid,Penalty.baseFee,z]).trans m)
  exact mul_le_mul_of_nonneg_left (by gcongr; linarith) billFee_pos.le

#print axioms billCash_pos
/-- Evaluate a lower bound for the raw gain at zero (sec:reuse). -/
lemma billCash_zero : billHigh 1 ≤ billCash 0 := by
  have e := billCash_low (x := 0) (by norm_num)
  simpa [deficit,shortfall,billHigh,max_eq_left (by norm_num [keep] : 0 ≤ keep)] using e

/-- Pay for the middle branch with the raw return allowance (sec:reuse). -/
lemma billReturn_pos (h : 0 ≤ x) :
    Penalty.mid x ≤ spend*x^3+decay*billCash 0 := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left billCash_zero decay_pos.le))
  norm_num [Penalty.mid,billHigh,billFee,big,θ,z,Penalty.baseFee,keep,spend,decay,stretch]
  linarith only [h,sq_nonneg (x-173/1000),mul_nonneg h (sq_nonneg (x-173/1000))]

/-- Cover the excess branch near one with the raw return allowance (sec:reuse). -/
lemma billReturn_neg (h : 0 ≤ x) : negSide x ≤ decay*billCash 0 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left billCash_zero decay_pos.le)
  norm_num [negSide,lam,billHigh,Penalty.mid,billFee,big,θ,z,Penalty.baseFee,keep,decay,stretch]
  linarith only [h,sq_nonneg (x-317/1000),mul_nonneg h (sq_nonneg (x-317/1000))]
/-- Compare the transition interval with the upper raw branch (sec:reuse). -/
lemma billTurn_low (a : 0 ≤ turnAt x) (b : turnAt x ≤ keep) :
    negSide (x-1) ≤ decay * billHigh (1-turnAt x) := by
  norm_num [turnAt,stretch,β,keep] at a b
  have l : 0 ≤ x-148/100 := by linarith only [a]
  have r : 0 ≤ 152/100-x := by linarith only [b]
  norm_num [negSide,billHigh,Penalty.mid,billFee,turnAt,lam,z,Penalty.baseFee,big,
    θ,decay,stretch,β,keep]
  linarith only [r,mul_nonneg r l,pow_nonneg r 3]
/-- Use the adjusted gain at the second penalty throughout the transition (sec:reuse). -/
lemma billTurn_cash (a : 0 ≤ turnAt x) (h : x ≤ 165/100) :
    negSide (x-1) ≤ decay * billCash (turnAt x) := by
  have e : turnAt x ≤ 1 := by norm_num [turnAt,stretch,β]; linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (billCash_low e) decay_pos.le)
  rcases le_total (turnAt x) keep with g|g
  · refine (billTurn_low a g).trans_eq ?_
    rw [deficit,shortfall,max_eq_left (sub_nonneg.mpr g),billHigh]
    ring
  · rw [deficit,shortfall,max_eq_right (sub_nonpos.mpr g)]
    norm_num
    exact turn_high h

#print axioms billTurn_cash
/-- Verify the adjusted return inequality on the left (sec:reuse). -/
lemma billReturn_left (a : x ≤ 1) :
    Flow.cubic x ≤ spend*Flow.first x^3+decay*billCash (Flow.second x) := by
  have e := sub_nonneg.mpr a
  rw [second_zero a,cubic_of_le a,Flow.first,max_eq_left e]
  exact billReturn_pos e

/-- Verify the adjusted return inequality on the right (sec:reuse). -/
lemma billReturn_right (a : 1 ≤ x) : Flow.cubic x ≤ decay * billCash (Flow.second x) := by
  rcases le_total (165/100) x with h|h
  · exact (return_far h).trans (mul_nonneg decay_pos.le (billCash_pos (Flow.second_pos x)))
  have e : 0 ≤ β-x := by norm_num [β]; linarith only [h]
  rw [cubic_of_ge a,Flow.second,max_eq_left e]
  change negSide (x-1) ≤ decay*billCash (max (turnAt x) 0)
  rcases le_total (turnAt x) 0 with c|c
  · rw [max_eq_right c]
    exact billReturn_neg (sub_nonneg.mpr a)
  · rw [max_eq_left c]
    exact billTurn_cash c h

/-- Obtain the raw return comparison for the clipped cubic (sec:reuse). -/
theorem billReturn_scalar (x : ℝ) :
    clipped x ≤ spend*Flow.first x^3+decay*billCash (Flow.second x) := by
  have p := mul_nonneg spend_pos.le (pow_nonneg (Flow.first_pos x) 3)
  refine max_le ?_ (add_nonneg p (mul_nonneg decay_pos.le (billCash_pos (Flow.second_pos x))))
  rcases le_total x 1 with h|h
  · exact billReturn_left h
  · exact (billReturn_right h).trans (le_add_of_nonneg_left p)

#print axioms billReturn_scalar

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
