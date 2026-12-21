import Connes.PinScore.Count
import Deprecated.Connes.PinScore.Setup

/-! Declarations formerly in `Connes.PinScore.Count` that no main theorem uses. -/

/-! Weighted sums of finite question lists, with or without repeated entries. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem indicator_count (L : List X) (h : L.Nodup) (x : X) : L.count x =
    if x ∈ L then 1 else 0 := by
  split
  next hx => exact List.count_eq_one_of_mem h hx
  next hx => exact List.count_eq_zero_of_not_mem hx

#print axioms indicator_count
end MIPStar.Connes.PinScore
