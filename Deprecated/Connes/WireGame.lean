import Connes.WireGame
import Deprecated.Connes.WireLabels
import Deprecated.Connes.TritMass

/-! Declarations formerly in `Connes.WireGame` that no main theorem uses. -/

/-! WIRE §1. Alice reads either one branch of a split gate or one
physical side of an old box. Bob reports just one sign of a gate.
Reusing that sign can identify constraints coming from several gates. -/
namespace MIPStar.Connes.Wire

open Square Win Trit
variable {n m w : ℕ} (c : Board n m) (s : Plan n w)

def spec := Rule.spec idxA (Equiv.refl (Fin w)) (rules c s)

def game : CGame := (spec c s).game

theorem pos : 0 < (spec c s).pairs.length := by
  have t := has_cal c s (c.Y 0) 0
  have k : (calRule c s (c.Y 0) 0).accept 2 (phase (c.color (c.Y 0)) 0) = false := by
    simp [calRule]
  exact List.length_pos_of_mem (Rule.fails idxA (Equiv.refl _) (rules c s) t k).1

theorem row_mass : (rows c s).length ≤ n*6 := by
  trans (List.finRange n).length * 6
  · apply flat_bound
    intro x
    trans (List.finRange 2).length * 3
    · apply flat_bound
      intro p
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    · simp
  · simp

theorem mass : (spec c s).pairs.length ≤ n*6 + m*2 + c.samples.length*2 := by
  apply (Rule.mass _ _ _).trans
  rw [rules,List.length_append,List.length_append]
  apply Nat.add_le_add
  · apply Nat.add_le_add (row_mass c s)
    trans (List.finRange m).length * 2
    · apply flat_bound
      intro y
      simp
    · simp
  · apply flat_bound
    intro xy
    simp

#print axioms pos
#print axioms mass

end MIPStar.Connes.Wire
