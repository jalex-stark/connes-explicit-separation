import Connes.GapFormal.RollReturn

/-! costtranscript.tex. Forgetting a hash can only decrease the disagreement. -/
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

open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real
variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]
variable [DecidableEq ι] [DecidableEq κ] [Fintype G] [Fintype L]
  (D : Projectors L κ) (C : Projectors P ι) (K : Projectors G ι) (Y : Matrix κ ι ℂ)

/-- A pointwise larger weight increases the opposite cost (sec:sums). -/
lemma bill_mono {v w : G → L → ℝ} (h : ∀ g l, v g l ≤ w g l) :
    bill D K Y v ≤ bill D K Y w :=
  sum_le_sum fun g _ => sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (h g l) (sqF_nn _)

variable [DecidableEq A]
/-- Pull grouping of the right outcomes back into the cost weights (sec:sums). -/
lemma bill_right (f : P → A) (w : A → L → ℝ) :
    bill D (HS.coarse C f) Y w = bill D C Y (fun i l => w (f i) l) := by
  simp only [bill,HS.coarse,group_r,Finset.mul_sum]
  rw [sum_comm,sum_comm (f:=fun i l => w (f i) l*sqF (D.E l*Y*C.E i))]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_ite]

/-- Disagreement is the cost with the inequality indicator (sec:sums). -/
lemma wrong_eq (R : Projectors A κ) (S : Projectors A ι) :
    wrong R S Y = bill R S Y (fun g l => tag (l ≠ g)) := by
  rw [wrong,bill,sum_comm,← resolve_l R Y,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← resolve_r S (R.E a*Y),sub_eq_iff_eq_add]
  have w (b : A) (x : ℝ) : tag (a ≠ b)*x+(if a = b then x else 0) = x := by
    by_cases h : a = b <;> simp [tag,h]
  conv_lhs => arg 2; ext b; rw [← w b (sqF (R.E a*Y*S.E b))]
  simp [sum_add_distrib]

/-- Express disagreement of two grouped measurements in the original outcomes (sec:sums). -/
theorem wrong_bill (f : L → A) (e : P → A) :
    wrong (HS.coarse D f) (HS.coarse C e) Y =
      bill D C Y (fun i l => tag (f l ≠ e i)) := by
  rw [wrong_eq,bill_coarse,bill_right]

/-- Forgetting the hash coordinate can only reduce disagreement (sec:sums). -/
theorem forget [DecidableEq B] (f : L → A) (e : P → A) (u : A → B) :
    wrong (HS.coarse D (fun l => u (f l))) (HS.coarse C (fun i => u (e i))) Y ≤
    wrong (HS.coarse D f) (HS.coarse C e) Y := by
  rw [wrong_bill,wrong_bill]
  exact bill_mono D C Y fun _ _ => tag_le fun n h => n (congrArg u h)

#print axioms wrong_bill
#print axioms forget
end MIPStar.GapFormal.ScalePrice.First.Stage
