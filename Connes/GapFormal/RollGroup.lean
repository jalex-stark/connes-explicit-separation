import Connes.GapFormal.RollRoot

/-! costtranscript.tex. Cross terms in a grouping by measured claims. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Stage
open Signal (Draw)
open Wire Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Par" => (Draw.uniform F)
local notation "Keys" => (Draw.uniform (Report F))

open HS Matrix Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgePath Real
variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]

/-- Real indicator of a proposition (sec:sums). -/
def tag (p : Prop) : ℝ := if p then 1 else 0

/-- Indicators are nonnegative (sec:sums). -/
lemma tag_nn (p : Prop) : 0 ≤ tag p := by unfold tag; split <;> norm_num

/-- Implication bounds the corresponding indicators (sec:sums). -/
lemma tag_le {p q : Prop} (h : p → q) : tag p ≤ tag q := by
  by_cases k : p
  · simp [tag,k,h k]
  simpa only [tag,if_neg k] using tag_nn q

variable [DecidableEq A] (f : P → A) (b : A → Prop) (V : P → Matrix κ ι ℂ)

/-- Sum squared norms after grouping reports by their observed claims (sec:sums). -/
def grouped := ∑ a, tag (b a)*sqF (∑ i, if f i = a then V i else 0)
/-- Sum the individual squared norms before grouping (sec:sums). -/
def separate := ∑ i, tag (b (f i))*sqF (V i)

/-- Grouped cost is nonnegative (sec:sums). -/
lemma grouped_nn : 0 ≤ grouped f b V :=
  sum_nonneg fun _ _ => mul_nonneg (tag_nn _) (sqF_nn _)

/-- Enlarging the accepted event increases grouped cost (sec:sums). -/
lemma grouped_mono {b c : A → Prop} (h : ∀ a, b a → c a) :
    grouped f b V ≤ grouped f c V :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (tag_le (h a)) (sqF_nn _)

/-- Expand a squared norm of a sum into all cross terms (sec:sums). -/
lemma cross (W : P → Matrix κ ι ℂ) :
    sqF (∑ i, W i) = ∑ i, ∑ j, dot (W i) (W j) := by
  simp only [sqF,dot,conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,tr_sum]
  rw [sum_comm]

/-- Keep precisely the cross terms of reports in the same accepted group (sec:sums). -/
theorem expand_group :
    grouped f b V = ∑ i, ∑ j, if f i = f j then tag (b (f i))*dot (V i) (V j) else 0 := by
  simp only [grouped,cross,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (f i)]
  · rw [if_pos rfl]
    by_cases h : f i = f j
    · rw [if_pos h.symm,if_pos h]
    simp [Ne.symm h,h,dot,tr]
  · intro a _ ha
    simp [Ne.symm ha,dot,tr]
  · simp

#print axioms expand_group
end MIPStar.GapFormal.ScalePrice.First.Stage
