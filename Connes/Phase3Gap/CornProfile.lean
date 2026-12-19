import Connes.Phase3Obstruction.ZephyrResult

namespace MIPStar.Connes.Phase3Obstruction.Zephyr
open Atlas (rateTip plainRate flatMean flatBase first second arm link span commute order fromA fromB)
open Compass (axis step bend)
open North (totalRate fullRate extra baseRate lampRate pairRate charge mean)
open AltPort Crown Weighted Hinge
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem folded :
    let t := tiny 125/(3293/100)
    Fits (161*t) (109*t) (4118/100*t) (4118/100*t)
      ⟨9482*t,2638*t,962*t,2444*t,7402*t,8594*t,8486*t⟩ (44109*t) := by
  norm_num [Fits,North.totalRate,North.fullRate,North.extra,North.baseRate,Fare.shearRate,Atlas.rateTip,
    Ledger.load,Ledger.path,tiny,North.lampRate,North.pairRate,Atlas.plainRate,North.charge,North.mean,Atlas.flatMean,
    Atlas.flatBase,Compass.axis,Atlas.first,Atlas.second,Atlas.arm,Atlas.link,Atlas.span,Atlas.commute,Atlas.order,Atlas.fromA,Atlas.fromB,Compass.step,Compass.bend,North.toll,North.fee]

#print axioms folded
end MIPStar.Connes.Phase3Obstruction.Zephyr
