import Connes.PinScore.Board

/-! Declarations formerly in `Connes.PinScore.Board` that no main theorem uses. -/

/-! One orientation as 28 repeated checks per tagged comparison and one unit per signed cell. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)

def pack (d : Draw l w) : List (Slot l w × Slot l w) :=
  let x := yes (s d.1).key
  let y := yes d.2
  let u := row d.1
  [(u,row (d.1+1))] ++ List.replicate 3 (x,u) ++ List.replicate 6 (u,x) ++
  List.replicate 7 (u,y) ++ List.replicate 7 (x,x) ++ List.replicate 4 (u,u)

def tickets := (touched s).map edge ++ (draws s).flatMap (pack s)

theorem pack_length (L : List (Draw l w)) :
    (L.flatMap (pack s)).length = 28 * L.length := by
  induction L with
  | nil => simp
  | cons z L h =>
    rw [List.flatMap_cons,List.length_append,h]
    have a : (pack s z).length = 28 := by simp [pack]
    rw [a,List.length_cons]
    omega

theorem tickets_length : (tickets s).length = mass s := by
  rw [tickets,List.length_append,List.length_map,pack_length,mass]

def count (x y : Slot l w) := (tickets s).count (x,y)

noncomputable def one : Game (Slot l w) (Slot l w) Bit Bit where
  w x y := count s x y
  w_nonneg _ _ := Nat.cast_nonneg _
  V := test s

noncomputable def twin : Game (Slot l w) (Slot l w) Bit Bit where
  w x y := count s x y + (count s y x : ℝ)
  w_nonneg _ _ := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  V := test s

#print axioms tickets_length
#print axioms count
#print axioms one
#print axioms twin
end MIPStar.Connes.PinScore
