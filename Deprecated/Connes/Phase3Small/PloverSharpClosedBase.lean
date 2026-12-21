import Deprecated.Connes.Phase3Small.Plover
import Deprecated.Connes.Phase3Small.HarborRead

namespace MIPStar.Connes.Phase3Small.PloverSharp
open Plover

set_option maxHeartbeats 5500000
set_option maxRecDepth 32768
theorem checked : Harbor.Ready (w:=mask) false centers sheet PloverPayload.plan Braid.Frame.table old 111000 :=
  by decide +kernel

end MIPStar.Connes.Phase3Small.PloverSharp
