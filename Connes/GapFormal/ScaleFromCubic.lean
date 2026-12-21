import Connes.GapFormal.CorrectLegal

/-! costscaleprice.tex, sec:scaleprice. All soundness steps after the cubic source. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

open Lists Signal Connes.Dinur.BridgeJoin
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype F] [DecidableEq F]

variable [Nonempty X] [CharP F 2] (g : Source X Y I J F)

include g in
/-- sec:scaleprice. Apply the proved collision bound to a cubic source of the stated size. -/
theorem from_cubic_trial (n : Sizes X Y F) :
    HasTrial :=
  from_collision_trial g n (Correction.collision n.field)

end MIPStar.GapFormal.ScalePrice.Codes
