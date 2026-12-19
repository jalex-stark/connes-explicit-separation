import Connes.Phase3Wing.LanternBudget

namespace MIPStar.Connes.Phase3Wing.Lantern
set_option maxHeartbeats 3000000

theorem prep_limit : Limit 1000 0 0 2415 0 1000 4761 := by
  unfold Limit
  decide +kernel

theorem initial_limit : Limit 3415 0 0 3830 1000 1000 12785 := by
  unfold Limit
  decide +kernel

theorem close_limit : Limit 4868 708 354 5245 0 1000 18478 := by
  unfold Limit
  decide +kernel

theorem middle_limit : Limit 7148 500 250 7660 2000 2000 27255 := by
  unfold Limit
  decide +kernel

theorem last_limit : Limit 7148 500 250 7660 6000 2000 29192 := by
  unfold Limit
  decide +kernel

#print axioms middle_limit
end MIPStar.Connes.Phase3Wing.Lantern
