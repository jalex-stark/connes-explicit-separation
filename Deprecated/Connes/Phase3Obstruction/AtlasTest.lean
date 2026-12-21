import Deprecated.Connes.Phase3Obstruction.AtlasResult

namespace MIPStar.Connes.Phase3Obstruction.Atlas
open AltPort Crown Weighted Hinge
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem profile :
    let t := tiny 126/573
    Fits (3092*t) (123*t) (117*t) (1291*t)
      ⟨86075*t,20150*t,8976*t,123660*t,310572*t,465119*t,246789*t⟩ (2160000*t) := by
  norm_num [Fits,totalRate,fullRate,extra,baseRate,Fare.shearRate,rateTip,
    Ledger.load,Ledger.path,tiny,lampRate,pairRate,plainRate,charge,mean,flatMean,
    flatBase,axis,first,second,arm,link,span,commute,order,fromA,fromB,step,bend,toll]

#print axioms profile

theorem older :
    let t := tiny 126/709
    Fits (4056*t) (123*t) (117*t) (1291*t)
      ⟨86075*t,20150*t,8976*t,142680*t,348612*t,681269*t,544393*t⟩ (2160000*t) := by
  norm_num [Fits,totalRate,fullRate,extra,baseRate,Fare.shearRate,rateTip,
    Ledger.load,Ledger.path,tiny,lampRate,pairRate,plainRate,charge,mean,flatMean,
    flatBase,axis,first,second,arm,link,span,commute,order,fromA,fromB,step,bend,toll]

#print axioms older

end MIPStar.Connes.Phase3Obstruction.Atlas
