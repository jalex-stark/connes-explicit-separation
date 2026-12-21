import Connes.Phase3Wing.LanternLimits
import Deprecated.Connes.Phase3Wing.LanternBudget

/-! Declarations formerly in `Connes.Phase3Wing.LanternLimits` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Wing.Lantern
set_option maxHeartbeats 3000000

theorem initial_limit : Limit 3415 0 0 3830 1000 1000 12785 := by
  unfold Limit
  decide +kernel

theorem middle_limit : Limit 7148 500 250 7660 2000 2000 27255 := by
  unfold Limit
  decide +kernel

#print axioms middle_limit
end MIPStar.Connes.Phase3Wing.Lantern
