import Deprecated.Connes.Phase3Small.Auk
import Deprecated.Connes.Phase3Small.LoftRead

namespace MIPStar.Connes.Phase3Small.Auk

set_option maxHeartbeats 5500000
set_option maxRecDepth 32768
theorem checked : Loft.Ready (w:=mask) false centers sheet AukPayload.plan Braid.Frame.table old 115000 :=
  by decide +kernel

end MIPStar.Connes.Phase3Small.Auk
