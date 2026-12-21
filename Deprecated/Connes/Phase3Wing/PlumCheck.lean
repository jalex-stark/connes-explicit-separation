import Deprecated.Connes.Phase3Wing.PlumCheckBase
import Deprecated.Connes.Phase3Wing.CleanGuide
import Deprecated.Connes.Twine.Pins

/-! Declarations formerly in `Connes.Phase3Wing.PlumCheck` that no main theorem uses. -/

/-! Each positive comparison is certified by a measured gate or box.
The support check singles out exactly where the signed readout is needed. -/
namespace MIPStar.Connes.Phase3Wing.Plum

open Square Prism
open Harp (table plan)

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem count : (Clip.rules scheme).length = 261 := by decide

end MIPStar.Connes.Phase3Wing.Plum
