import Deprecated.Connes.PinScore.Test

/-! One orientation as 28 repeated checks per tagged comparison and one unit per signed cell. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)

def edge (z : Fin w × Fin w) : Slot l w × Slot l w := (.inl z.1,.inl z.2)

end MIPStar.Connes.PinScore
