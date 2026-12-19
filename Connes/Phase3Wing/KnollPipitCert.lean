import Connes.Phase3Wing.KnollPipitCheck
import Connes.Phase3Small.Pipit

namespace MIPStar.Connes.Phase3Wing.Knoll.Pipit
open Phase3Small Phase3Small.Pipit
set_option maxHeartbeats 6500000
set_option maxRecDepth 32768

theorem format : Dock.Format PipitPayload.plan Braid.Frame.table aim :=
  ⟨by decide,rfl,rfl,by decide +kernel⟩

theorem checked : Active (w:=mask) true centers sheet PipitPayload.plan
    Braid.Frame.table aim oldAgain 384000 := by decide +kernel

#print axioms format
#print axioms checked
end MIPStar.Connes.Phase3Wing.Knoll.Pipit
