import Connes.TritLabels
import Deprecated.Connes.SquareBoard

/-! Declarations formerly in `Connes.TritLabels` that no main theorem uses. -/

/-! TRIT §1. The two ordinary answers name entries of one fibre of
a four-way measurement. The third answer denotes the entire other fibre. -/
namespace MIPStar.Connes.Trit

open Square Win

theorem side_box : ∀ c p i, side c (box c p i) = p := by decide
theorem slot_inj : ∀ i k, slot i = slot k → i = k := by decide
theorem other : ∀ p, opp (opp p) = p := by decide

theorem answer_slot : ∀ j p a i, answer j p a = slot i ↔ label j p i = a := by decide
theorem answer_null : ∀ j p a, answer j p a = 2 ↔ split j a ≠ p := by decide

theorem shade_slot : ∀ c p b i, shade c p b = slot i ↔ box c p i = b := by decide
theorem shade_null : ∀ c p b, shade c p b = 2 ↔ side c b ≠ p := by decide

variable {n m : ℕ}

#print axioms answer_slot
#print axioms shade_null

end MIPStar.Connes.Trit
