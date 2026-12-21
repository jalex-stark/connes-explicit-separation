import Connes.TritGame
import Deprecated.Connes.TritLabels

/-! Declarations formerly in `Connes.TritGame` that no main theorem uses. -/

/-! TRIT §1. A three-answer versus two-answer verifier. The indicator
questions for Bob are shared by every Alice question. Three further
questions suffice to calibrate the physical sides of all boxes. -/
namespace MIPStar.Connes.Trit

open Square Win
variable {n m : ℕ} (c : Board n m)

/-- Every non-magic row has two filled opposite slots with the correct colors. -/
def covered : Bool :=
  (List.finRange n).all fun x => (c.row x).isSome || paired c x (key c x)

def game : CGame := (spec c).game

theorem extend_iff (x : Fin n) (p : K) (y : Fin m) (b : I) (a : J) :
    extend c x p y b a = true ↔ ∃ i, answer (key c x) p i = a ∧ c.check x y i b = true := by
  simp [extend]

theorem clean (x : Fin n) (p : K) (y : Fin m) (b : I) (a : J)
    (e : extend c x p y b a = false) : useful c x p y b = true := by
  rw [useful,Bool.not_eq_true',Bool.eq_false_iff]
  intro h
  have g := List.all_eq_true.mp h a (by simp)
  rw [e] at g
  contradiction

theorem has_original {x : Fin n} {p : K} {y : Fin m} {b : I} {a : J}
    (u : y ∈ c.choices x) (e : extend c x p y b a = false) :
    (mainQ x p,individual y b) ∈ (spec c).pairs := by
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨(x,y),(c.sampled x y).mpr u,?_⟩
  exact List.mem_flatMap.mpr ⟨p,by simp,List.mem_map.mpr
    ⟨b,List.mem_filter.mpr ⟨by simp,clean c x p y b a e⟩,rfl⟩⟩

theorem has_selector (y : Fin m) (p : K) :
    (checkQ y p,selector (c.color y)) ∈ (spec c).pairs := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨y,by simp,List.mem_flatMap.mpr ⟨p,by simp,?_⟩⟩
  exact List.mem_cons_self

theorem has_indicator (y : Fin m) (p i : K) :
    (checkQ y p,individual y (box (c.col y) p i)) ∈ (spec c).pairs := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨y,by simp,List.mem_flatMap.mpr ⟨p,by simp,?_⟩⟩
  fin_cases i <;> simp

theorem pos : 0 < (spec c).pairs.length :=
  List.length_pos_of_mem (has_selector c (c.Y 0) 0)

#print axioms has_original
#print axioms has_indicator
#print axioms pos

end MIPStar.Connes.Trit
