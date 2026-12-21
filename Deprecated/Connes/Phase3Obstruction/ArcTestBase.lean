import Deprecated.Connes.Phase3Obstruction.ArcStart

namespace MIPStar.Connes.Phase3Obstruction.Arc
open AltPort Crown Weighted Hinge
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem numerals : weight 46 = 43676/4096 ∧ age 46 = 1740436/4096 := by
  norm_num [weight,age,levelFee,level]

end MIPStar.Connes.Phase3Obstruction.Arc
