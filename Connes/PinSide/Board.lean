import Connes.PinScore.Book
import Connes.PinScore.Reverse

/-! One-sided design. All of Alice’s questions are signs, including unary tests. -/
namespace MIPStar.Connes.PinSide

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open BinaryScore (reject cost)
open PinScore

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)
variable (e : Fin l → Fin w)

def claimed (i : Fin l) (x : Fin w) : Prop :=
  x = (s i).key.1 ∨ x ∈ (s i).tests.map Prod.fst

instance (i : Fin l) (x : Fin w) : Decidable (claimed s i x) := by
  unfold claimed
  infer_instance

def Free : Prop := ∀ i, ¬ claimed s i (e i)

def check : Slot l w → Slot l w → Bit → Bit → Bool
  | .inl x, .inl y, a, b => test s (.inl x) (.inl y) a b
  | .inl x, .inr i, a, b =>
      if claimed s i x then test s (.inl x) (.inr i) a b else decide (b=0)
  | .inr _, _, _, _ => true

def group (d : Draw l w) : List (Slot l w × Slot l w) :=
  let x := yes (s d.1).key
  let y := yes d.2
  let u := row d.1
  List.replicate 2 (.inl (e d.1),u) ++
    List.replicate 8 (x,u) ++ List.replicate 8 (y,u) ++
    List.replicate 12 (x,x) ++ List.replicate 8 (y,y)

def schedule := (touched s).map edge ++ (touched s).map (Prod.swap ∘ edge) ++
  (draws s).flatMap (group s e)

def sizeWeight := 2 * (touched s).length + 38 * (draws s).length

theorem group_length (L : List (Draw l w)) :
    (L.flatMap (group s e)).length = 38 * L.length := by
  induction L with
  | nil => simp
  | cons z L h =>
    rw [List.flatMap_cons,List.length_append,h]
    have a : (group s e z).length = 38 := by simp [group]
    rw [a,List.length_cons]
    omega

theorem schedule_length : (schedule s e).length = sizeWeight s := by
  rw [schedule,List.length_append,List.length_append,List.length_map,List.length_map,
    group_length,sizeWeight,two_mul]

def weight (x y : Slot l w) := (schedule s e).count (x,y)

noncomputable def board : Game (Slot l w) (Slot l w) Bit Bit where
  w x y := weight s e x y
  w_nonneg _ _ := Nat.cast_nonneg _
  V := check s

attribute [local instance] PinScore.slot_beq in
theorem total_board : (board s e).total = (sizeWeight s : ℝ) := by
  have h := list_count (schedule s e) (fun _ _ => (1:ℝ))
  simpa [Game.total,board,weight,List.map_const',schedule_length] using h

#print axioms board
#print axioms schedule_length
#print axioms total_board
end MIPStar.Connes.PinSide
