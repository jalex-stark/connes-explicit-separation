import Deprecated.Connes.PinScore.ReduceBase
import Deprecated.Connes.PinScore.Setup
import Deprecated.Connes.PinScore.Reverse
import Deprecated.Connes.SyncScore.Setup
import Deprecated.Connes.BinaryScore.Penalty

/-! Declarations formerly in `Connes.PinScore.Reduce` that no main theorem uses. -/

/-! One binary question per row and one per existing sign. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open EventScore (Right corr_dot corr_l corr_r)
open BinaryScore (bits dprod dprod_swap)
open SyncScore (event Model agree symmetry)

variable {l w : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (S : CoStrategy (Right (Fin l) (Fin w) J) (Right (Fin l) (Fin w) J) Bool Bool H)
    (hs : ∀ z a b, a ≠ b → S.corr z z a b = 0)

theorem read_zero (i : Fin l) : read (w := w) (.inr i) 0 = true := rfl

include hs

end MIPStar.Connes.PinScore
