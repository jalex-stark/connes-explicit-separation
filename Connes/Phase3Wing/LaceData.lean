import Connes.Phase3Wing.CleanGuide
import Connes.Twine.ShortCheck
import Connes.Taper.LineCheck

/-! The two unpaired ternary schemes retain the selectors in the
original guide. The comparison stays with the active projection. -/
namespace MIPStar.Connes.Phase3Wing.Lace
open Square
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Short
open Twine.Short
theorem direct : Refine.Direct Twine.Frame.table Twine.Pins.plan (Fin.append scheme extra) guide :=
  ⟨by decide +kernel,by decide +kernel⟩
theorem early : directPairs 99 guide = true := by decide +kernel
#print axioms direct
#print axioms early
end Short

namespace Line
open Taper.Line
theorem direct : Refine.Direct Twine.Frame.table Twine.Pins.plan (Fin.append scheme extra) guide :=
  ⟨by decide +kernel,by decide +kernel⟩
theorem early : directPairs 98 guide = true := by decide +kernel
#print axioms direct
#print axioms early
end Line
end MIPStar.Connes.Phase3Wing.Lace
