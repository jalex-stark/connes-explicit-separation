import Deprecated.Connes.Phase3Small.FlintWeightedBase
import Deprecated.Connes.Phase3Small.FlintClosed
import Deprecated.Connes.Phase3Small.Basis

/-! Declarations formerly in `Connes.Phase3Small.FlintWeighted` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Small.Flint
open Crown
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

theorem weighted : Duo.Result small 51 53 527 :=
  weighted_of (b:=34) (r:=192) FlintPayload.forces Carry.no

end MIPStar.Connes.Phase3Small.Flint
