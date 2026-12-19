import Connes.Phase3Obstruction.ZephyrResult

namespace MIPStar.Connes.Phase3Obstruction.Zephyr
open Atlas (rateTip plainRate flatMean flatBase first second arm link span commute order fromA fromB)
open Compass (axis step bend)
open North (totalRate fullRate extra baseRate lampRate pairRate charge mean)
open AltPort Crown Weighted Hinge
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem profile :
    let t := tiny 125/385
    Fits (3092*t) (123*t) (117*t) (1291*t)
      ⟨86075*t,20150*t,8976*t,123660*t,310572*t,465119*t,246789*t⟩ (2160000*t) := by
  norm_num [Fits,North.totalRate,North.fullRate,North.extra,North.baseRate,Fare.shearRate,Atlas.rateTip,
    Ledger.load,Ledger.path,tiny,North.lampRate,North.pairRate,Atlas.plainRate,North.charge,North.mean,Atlas.flatMean,
    Atlas.flatBase,Compass.axis,Atlas.first,Atlas.second,Atlas.arm,Atlas.link,Atlas.span,Atlas.commute,Atlas.order,Atlas.fromA,Atlas.fromB,Compass.step,Compass.bend,North.toll,North.fee]

#print axioms profile

theorem older :
    let t := tiny 125/471
    Fits (4056*t) (123*t) (117*t) (1291*t)
      ⟨86075*t,20150*t,8976*t,142680*t,348612*t,681269*t,544393*t⟩ (2160000*t) := by
  norm_num [Fits,North.totalRate,North.fullRate,North.extra,North.baseRate,Fare.shearRate,Atlas.rateTip,
    Ledger.load,Ledger.path,tiny,North.lampRate,North.pairRate,Atlas.plainRate,North.charge,North.mean,Atlas.flatMean,
    Atlas.flatBase,Compass.axis,Atlas.first,Atlas.second,Atlas.arm,Atlas.link,Atlas.span,Atlas.commute,Atlas.order,Atlas.fromA,Atlas.fromB,Compass.step,Compass.bend,North.toll,North.fee]

#print axioms older

end MIPStar.Connes.Phase3Obstruction.Zephyr
