import Connes.PinSide.Board
import Connes.PinScore.RowsOnly

/-! No row question has positive weight on Alice’s side. -/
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

attribute [local instance] PinScore.slot_beq in
theorem signs_only : RowsOnly (board s e) (.inl : Fin w → Slot l w) := by
  refine ⟨Sum.inl_injective,fun x hx y => ?_⟩
  have h0 : (x,y) ∉ schedule s e := by
    intro h
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · obtain ⟨z,_,hz⟩ := List.mem_map.mp h
        exact hx ⟨z.1,(Prod.mk.inj hz).1⟩
      · obtain ⟨z,_,hz⟩ := List.mem_map.mp h
        exact hx ⟨z.2,(Prod.mk.inj hz).1⟩
    · obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp h
      rcases x with u|i
      · exact hx ⟨u,rfl⟩
      simp [group,yes] at hd
  change ((schedule s e).count (x,y) : ℝ) = 0
  rw [List.count_eq_zero_of_not_mem h0,Nat.cast_zero]

#print axioms signs_only
end MIPStar.Connes.PinSide
