import Connes.Phase3Wing.CleanGuide
import Connes.Phase3Wing.CleanFinish

/-! The selector in every recipe is the primary comparison of the
corresponding gate or box. -/
namespace MIPStar.Connes.Phase3Wing.Refine
open Square BlockWing.Span
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem direct : Direct Twine.Frame.table Twine.Pins.plan (Fin.append scheme extra) guide :=
  ⟨by decide +kernel,by decide +kernel⟩

#print axioms direct
end MIPStar.Connes.Phase3Wing.Refine
