import Connes.Phase3Small.Murre
import Connes.Phase3Small.HarborRead

namespace MIPStar.Connes.Phase3Small.Murre

set_option maxHeartbeats 5500000
set_option maxRecDepth 32768
theorem checked : Harbor.Ready (w:=mask) true centers sheet MurrePayload.plan Braid.Frame.table old 109000 :=
  by decide +kernel

#print axioms checked
end MIPStar.Connes.Phase3Small.Murre
