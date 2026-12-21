import Connes.WireLabels
import Deprecated.Connes.TritGame

/-! Declarations formerly in `Connes.WireLabels` that no main theorem uses. -/

/-! WIRE §1. Read a matching sign directly with a binary query.
An occurrence on an edge is tested separately by a three-outcome question
for the side. The proof for finite strategies may use *any* identification
of the binary queries. -/
namespace MIPStar.Connes.Wire

open Square Win Trit
variable {n m w : ℕ} (c : Board n m)

theorem phase_perm : ∀ j p q, phase j p = phase j q ↔ p = q := by decide
theorem physical : ∀ j b, phase j (side (some j) b) = Trit.bit (colsign b j 0) := by decide

theorem slot_idx : ∀ a, a ≠ 2 → slot (idx a) = a := by decide

theorem keep (k : J) (p : K) (j : J) (i : I) :
    row_ok k p j (answer k p i) (split j i) = true := by
  by_cases e : answer k p i = 2
  · rw [row_ok,if_pos e,decide_eq_true_eq]
    by_cases h : j = k
    · subst j
      exact Or.inr ((answer_null _ _ _).mp e)
    · exact Or.inl h
  · have t := (answer_slot k p i _).mp (slot_idx _ e).symm
    simp [row_ok,e,t]

#print axioms keep

end MIPStar.Connes.Wire
