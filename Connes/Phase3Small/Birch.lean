import Connes.Braid.FrameTable
import Connes.SquareBudget

/-! Temporarily omit the two side gates at each of two rows.
The original board remains the source of the encoded game. -/
namespace MIPStar.Connes.Phase3Small.Birch
open Square Win

def trimmed (x : Fin 51) : Bool := x == 43 || x == 34

def page : Board 51 31 :=
  { Braid.Frame.table with slot := fun x t z =>
      if (trimmed x && (t != 1)) then none else Braid.Frame.table.slot x t z }

def spare (x : Fin 51) (y : Fin 31) : Bool :=
  (x == 43 && (y == 11 || y == 30)) || (x == 34 && (y == 4 || y == 25))

theorem passage (x : Fin 51) (y : Fin 31) (h : y ∈ Braid.Frame.table.choices x)
    (v : spare x y = false) :
    y ∈ page.choices x ∧ ∀ a b, page.check x y a b = Braid.Frame.table.check x y a b := by
  by_cases c : trimmed x = true
  · have e : x = 43 ∨ x = 34 := by simpa [trimmed] using c
    have t : ∀ i : Fin 51, i = 43 ∨ i = 34 → ∀ j ∈ Braid.Frame.table.choices i,
        spare i j = false → j ∈ page.choices i ∧
          ∀ a b, page.check i j a b = Braid.Frame.table.check i j a b := by decide +kernel
    exact t _ e _ h v
  have f : trimmed x = false := Bool.eq_false_iff.mpr c
  constructor
  · simpa [page, Board.choices, Board.boxes, Board.one, f] using h
  · intro a b
    simp [page,Board.check,f]

#print axioms passage
end MIPStar.Connes.Phase3Small.Birch
