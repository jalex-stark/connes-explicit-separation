import Deprecated.Connes.Phase3Small.KestrelBillBase
import Deprecated.Connes.Phase3Small.Stem
import Deprecated.Connes.Phase3Small.KestrelPayload

/-! Declarations formerly in `Connes.Phase3Small.KestrelBill` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Small.Kestrel
open Double (atSlot)

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem checked : Stem.Ready (w:=mask) true centers sheet KestrelPayload.plan Braid.Frame.table
    design oldAgain 1000000 := by
  refine Stem.verify (by decide) (by decide +kernel) ?_ ?_ ?_
  · decide +kernel
  · decide +kernel
  · decide +kernel

end MIPStar.Connes.Phase3Small.Kestrel
