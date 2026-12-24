import Connes.Phase3Wing.Silica
import Deprecated.Connes.PinSide.Final

/-! Declarations formerly in `Connes.Phase3Wing.Silica` and `Connes.Phase3Wing.SilicaSetup`
that no main theorem uses. -/
namespace MIPStar.Connes.Phase3Wing.Silica
open Nacre Crown PinScore PinSide
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
variable {r : ℕ}

def thin : CGame := PinSide.compile scheme freeColumn

theorem thin_of (h : ¬ Phase3Gap.Point.Witness (tiny r)) :
    Result thin 60 157 (2*r+92) := by
  have v := PinSide.values scheme freeColumn ready free active model
    (Nacre.point_of h).finite
  rw [level,factor] at v
  exact finish (PinSide.sizes scheme freeColumn) v

end MIPStar.Connes.Phase3Wing.Silica
