import Connes.PinScore.Pack
import Connes.BinaryScore.Mass

/-! Exact total weights and local loss accounting. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open BinaryScore (reject cost)

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)
variable (p : Sheet l w)

local instance slot_beq : LawfulBEq (Slot l w) where
  rfl := by
    intro x
    cases x with
    | inl x => exact (show (x == x) = true by simp)
    | inr x => exact (show (x == x) = true by simp)
  eq_of_beq := by
    intro x y h
    cases x <;> cases y
    · exact congrArg Sum.inl (eq_of_beq h)
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (eq_of_beq h)

theorem total_one :
    (one s).total = (mass s : ℝ) := by
  have h := list_count (tickets s) (fun _ _ => (1 : ℝ))
  simpa [Game.total,one,count,List.map_const',tickets_length] using h

theorem total_twin :
    (twin s).total = 2 * (mass s : ℝ) := by
  rw [← total_one, two_mul]
  simp only [Game.total,twin,one,Finset.sum_add_distrib]
  exact congrArg (_ + ·) Finset.sum_comm

theorem combine (L : List (Draw l w)) (h : ∀ z ∈ L,
    ((pack s z).map (debit s p)).sum = otherChecks s p z) :
    (L.map (hit p ∘ label s)).sum +
      ((L.flatMap (pack s)).map (debit s p)).sum = (L.map (charge s p)).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have ht := ih fun z t => h z (List.mem_cons_of_mem _ t)
    simp only [List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,h d List.mem_cons_self]
    change hit p (label s d) + _ + _ = (hit p (label s d) + _) + _
    linarith only [ht]

theorem cost_one (hs : Ready s) : cost (one s) p = ((draws s).map (charge s p)).sum := by
  change (∑ x, ∑ y, ((tickets s).count (x,y) : ℝ) * reject (test s x y) (p x y)) = _
  rw [list_count _ (fun x y => reject (test s x y) (p x y))]
  change ((tickets s).map (debit s p)).sum = _
  rw [tickets,List.map_append,List.sum_append,List.map_map]
  have h := cells s p hs
  rw [labels,List.map_map] at h
  exact (congrArg (· + _) h).trans (combine _ _ _ (sum_pack s p hs))

#print axioms total_one
#print axioms total_twin
#print axioms cost_one
end MIPStar.Connes.PinScore
