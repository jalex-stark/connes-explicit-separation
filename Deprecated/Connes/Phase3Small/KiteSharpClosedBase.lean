import Deprecated.Connes.Phase3Small.Kite
import Deprecated.Connes.Phase3Small.HarborRead

namespace MIPStar.Connes.Phase3Small.KiteSharp
open Kite

set_option maxHeartbeats 5500000
set_option maxRecDepth 32768
theorem checked : Harbor.Ready (w:=mask) false centers sheet KitePayload.plan Braid.Frame.table old 110000 :=
  by decide +kernel

end MIPStar.Connes.Phase3Small.KiteSharp
