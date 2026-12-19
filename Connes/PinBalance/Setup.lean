import Connes.PinSide.Ledger

/-! Each row designates one player to receive the row question. Both receive all signs. -/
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

def chargeAt (b : Bool) (p : Sheet l w) := if b then reverse p else p

def turn (b : Bool) (z : Slot l w × Slot l w) := if b then z.swap else z

def move (d : Draw l w) : List (Slot l w × Slot l w) :=
  (group s e d).map (turn (left d.1))

def lookup : Slot l w → Slot l w → Bit → Bit → Bool
  | .inl x, y, a, b => check s (.inl x) y a b
  | .inr i, y, a, b => check s y (.inr i) b a

def list := (touched s).map edge ++ (touched s).map (Prod.swap ∘ edge) ++
  (draws s).flatMap (move s e left)

def times (x y : Slot l w) := (list s e left).count (x,y)

noncomputable def verifier : Game (Slot l w) (Slot l w) Bit Bit where
  w x y := times s e left x y
  w_nonneg _ _ := Nat.cast_nonneg _
  V := lookup s

theorem list_length : (list s e left).length = sizeWeight s := by
  rw [← schedule_length s e,list,schedule,List.length_append,List.length_append,
    List.length_append,List.length_append,List.length_flatMap,List.length_flatMap]
  simp [move]

attribute [local instance] PinScore.slot_beq in
theorem total : (verifier s e left).total = (sizeWeight s : ℝ) := by
  have h := list_count (list s e left) (fun _ _ => (1:ℝ))
  simpa [Game.total,verifier,times,List.map_const',list_length] using h

#print axioms verifier
#print axioms list_length
#print axioms total
end MIPStar.Connes.PinBalance
