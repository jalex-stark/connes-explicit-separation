import Connes.Phase3Small.Birch

/-! A separate control restores row 33 before the two Birch rows.
Its activation sign is D8, with direction read at rows 3 and 4. -/
namespace MIPStar.Connes.Phase3Small.Twig
open Square Win

def page : Board 51 31 :=
  { Braid.Frame.table with slot := fun x t z =>
      if ((Birch.trimmed x && (t != 1)) || ((x == 33) && (t != 0)))
      then none else Braid.Frame.table.slot x t z }

def spare (x : Fin 51) (y : Fin 31) : Bool :=
  Birch.spare x y || ((x == 33) && (y == 25 || y == 26))

def axis (x : Fin 51) : J := if x = 33 then 0 else 1

theorem passage (x : Fin 51) (y : Fin 31) (h : y ∈ Braid.Frame.table.choices x)
    (v : spare x y = false) :
    y ∈ page.choices x ∧ ∀ a b, page.check x y a b = Braid.Frame.table.check x y a b := by
  by_cases c : (Birch.trimmed x || x == 33) = true
  · have t : ∀ i : Fin 51, (Birch.trimmed i || i == 33) = true →
        ∀ j ∈ Braid.Frame.table.choices i, spare i j = false → j ∈ page.choices i ∧
          ∀ a b, page.check i j a b = Braid.Frame.table.check i j a b := by decide +kernel
    exact t _ c _ h v
  have f : Birch.trimmed x = false ∧ x ≠ 33 := by simpa using c
  constructor
  · simpa [page,Board.choices,Board.boxes,Board.one,f.1,f.2] using h
  · intro a b
    simp [page,Board.check,f.1,f.2]

theorem middle (x : Fin 51) (y : Fin 31) (h : y ∈ Birch.page.choices x) (v : x ≠ 33) :
    y ∈ page.choices x ∧ ∀ a b, page.check x y a b = Birch.page.check x y a b := by
  constructor
  · simpa [page,Birch.page,Board.choices,Board.boxes,Board.one,v] using h
  · intro a b
    simp [page,Birch.page,Board.check,v]

#print axioms passage
#print axioms middle
end MIPStar.Connes.Phase3Small.Twig
