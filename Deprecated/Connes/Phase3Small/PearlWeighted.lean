import Deprecated.Connes.Phase3Small.PearlWeightedBase
import Deprecated.Connes.Phase3Small.PearlClosed
import Deprecated.Connes.Phase3Small.Basis

/-! Declarations formerly in `Connes.Phase3Small.PearlWeighted` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Small.Choices
open Square
open Duo (Site site number)
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Pearl

end Pearl

end MIPStar.Connes.Phase3Small.Choices

namespace MIPStar.Connes.Phase3Small.Pearl
open Crown
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

theorem weighted : Duo.Result small 50 53 577 :=
  weighted_of (b:=59) (r:=192) PearlPayload.forces Carry.no

end MIPStar.Connes.Phase3Small.Pearl
