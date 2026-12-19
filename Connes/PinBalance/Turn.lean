import Connes.PinBalance.Setup

/-! Turning a row ticket exchanges the two arguments of its correlation. -/
namespace MIPStar.Connes.PinBalance

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open BinaryScore (reject cost)
open PinScore
open PinSide

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)
variable (e : Fin l → Fin w)
variable (left : Fin l → Bool)
variable (p : Sheet l w)

noncomputable def loss (z : Slot l w × Slot l w) : ℝ :=
  reject (lookup s z.1 z.2) (p z.1 z.2)

theorem rotated (x : Fin w) (y : Slot l w) (a b : Bit) :
    lookup s y (.inl x) a b = check s (.inl x) y b a := by
  rcases y with z | i
  · exact test_swap s (.inl z) (.inl x) a b
  · rfl

theorem moved (b : Bool) (x : Fin w) (y : Slot l w) :
    loss s p (turn b (.inl x,y)) = costAt s (chargeAt b p) (.inl x,y) := by
  cases b
  · rfl
  change reject (lookup s y (.inl x)) (p y (.inl x)) =
    reject (check s (.inl x) y) ((reverse p) (.inl x) y)
  unfold reject
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [rotated]; rfl

theorem move_sum (hs : Ready s) (he : Free s e) (d : Draw l w) (h : d ∈ draws s) :
    ((move s e left d).map (loss s p)).sum =
      detail s e (chargeAt (left d.1) p) d := by
  rw [← group_sum _ _ _ hs he d h,move,List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨x,y⟩ hx
  rcases x with u|i
  · exact moved s p _ u y
  · simp [group,yes] at hx

theorem two_hits (b : Bool) (d : Draw l w) : hit p (PinScore.label s d) +
    hit (reverse p) (PinScore.label s d) = hit (chargeAt b p) (PinScore.label s d) +
      hit (reverse (chargeAt b p)) (PinScore.label s d) := by
  cases b
  · rfl
  · exact add_comm _ _

#print axioms moved
#print axioms move_sum
#print axioms two_hits
end MIPStar.Connes.PinBalance
