import Deprecated.Connes.PinScore.PackBase
import Deprecated.Connes.BinaryScore.MassBase

/-! Exact total weights and local loss accounting. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open BinaryScore (reject cost)

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)
variable (p : Sheet l w)

local instance slot_beq : LawfulBEq (Slot l w) where
  rfl := by
    intro x
    cases x with
    | inl x => exact (show (x == x) = true by simp)
    | inr x => exact (show (x == x) = true by simp)
  eq_of_beq := by
    intro x y h
    cases x <;> cases y
    · exact congrArg Sum.inl (eq_of_beq h)
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (eq_of_beq h)

end MIPStar.Connes.PinScore
