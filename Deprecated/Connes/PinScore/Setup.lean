import Deprecated.Connes.PinScore.SetupBase
import Deprecated.Connes.BinaryScore.Score
import Deprecated.Connes.WireGame

/-! Declarations formerly in `Connes.PinScore.Setup` that no main theorem uses. -/

/-! Signed labels of the compact trit questions. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip

variable {l w : ℕ}

variable (s : Scheme l w)

def mass := (touched s).length + 28 * (draws s).length

end MIPStar.Connes.PinScore
