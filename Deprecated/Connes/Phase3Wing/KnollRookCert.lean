import Deprecated.Connes.Phase3Wing.KnollRookCheck
import Deprecated.Connes.Phase3Small.Rook

namespace MIPStar.Connes.Phase3Wing.Knoll.Rook
open Phase3Small Phase3Small.Rook
set_option maxHeartbeats 6500000
set_option maxRecDepth 32768

theorem format : Dock.Format RookPayload.plan Braid.Frame.table aim :=
  ⟨by decide,rfl,rfl,by decide +kernel⟩

theorem checked : Ready (w:=mask) true centers sheet RookPayload.plan
    Braid.Frame.table aim job oldAgain 384000 := by decide +kernel

end MIPStar.Connes.Phase3Wing.Knoll.Rook
