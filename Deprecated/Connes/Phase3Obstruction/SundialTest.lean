import Deprecated.Connes.Phase3Obstruction.SundialResult

namespace MIPStar.Connes.Phase3Obstruction.Sundial
open AltPort Crown Weighted Hinge
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem common :
    let t := 2*(71/100*tiny 120)
    Fits t t t t ⟨294*t,36*t,6*t,40*t,168*t,168*t,140*t⟩ (12288*t) := by
  norm_num [Fits,Solar.Invoice.totalRate,Solar.Invoice.fullRate,North.extra,Solar.Invoice.baseRate,Fare.shearRate,Atlas.rateTip,
    Ledger.load,Ledger.path,tiny,Dawn.Invoice.lampRate,Dawn.Invoice.pairRate,Dawn.Invoice.plainRate,Dawn.Slide.charge,Dawn.Slide.mean,Dawn.Slide.flatMean,
    Dawn.Slide.flatBase,Atlas.first,Atlas.second,Atlas.arm,Atlas.link,Atlas.span,Atlas.commute,Atlas.order,Atlas.fromA,Atlas.fromB,Dawn.Slide.step,Dawn.Slide.bend,Dawn.Slide.toll]

#print axioms common
end MIPStar.Connes.Phase3Obstruction.Sundial

namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge

theorem raw120 {d : ℕ} [NeZero d] {B : Base d} {D : CMatrix d}
    (u : Accel.Raw B D (2*(71/100*tiny 120))) (hd : IsSelfAdjoint D)
    (ha : hsNorm D = 1) : False := by
  exact Sundial.raw u ⟨u.r,u.t,u.cycle,u.tp,u.up,u.qp⟩ ⟨u.a,u.r,u.t,u.y⟩
    ⟨u.order.near,u.za.near,u.ra.near,u.rb.near,u.na.near,u.nb.near,u.cd.near⟩
    u.basic hd ha Sundial.common

theorem no120 : ¬ Witness (tiny 120) := by
  rintro ⟨d,k,T,u,v,ht,h,g⟩
  letI := Weighted.rows_ne ht
  exact raw120 (rawPrecise T u v (tiny_pos _).le h g) (weight_self T) (weight_unit T ht)

#print axioms raw120
#print axioms no120
end MIPStar.Connes.Phase3Obstruction

namespace MIPStar.Connes.Phase3Obstruction.Sundial
open AltPort Crown Weighted Hinge

theorem profile :
    let t := tiny 123/76
    Fits (3092*t) (123*t) (117*t) (1291*t)
      ⟨86075*t,20150*t,8976*t,123660*t,310572*t,465119*t,246789*t⟩ (2160000*t) := by
  norm_num [Fits,Solar.Invoice.totalRate,Solar.Invoice.fullRate,North.extra,Solar.Invoice.baseRate,Fare.shearRate,Atlas.rateTip,
    Ledger.load,Ledger.path,tiny,Dawn.Invoice.lampRate,Dawn.Invoice.pairRate,Dawn.Invoice.plainRate,Dawn.Slide.charge,Dawn.Slide.mean,Dawn.Slide.flatMean,
    Dawn.Slide.flatBase,Atlas.first,Atlas.second,Atlas.arm,Atlas.link,Atlas.span,Atlas.commute,Atlas.order,Atlas.fromA,Atlas.fromB,Dawn.Slide.step,Dawn.Slide.bend,Dawn.Slide.toll]

#print axioms profile

theorem older :
    let t := tiny 123/98
    Fits (4056*t) (123*t) (117*t) (1291*t)
      ⟨86075*t,20150*t,8976*t,142680*t,348612*t,681269*t,544393*t⟩ (2160000*t) := by
  norm_num [Fits,Solar.Invoice.totalRate,Solar.Invoice.fullRate,North.extra,Solar.Invoice.baseRate,Fare.shearRate,Atlas.rateTip,
    Ledger.load,Ledger.path,tiny,Dawn.Invoice.lampRate,Dawn.Invoice.pairRate,Dawn.Invoice.plainRate,Dawn.Slide.charge,Dawn.Slide.mean,Dawn.Slide.flatMean,
    Dawn.Slide.flatBase,Atlas.first,Atlas.second,Atlas.arm,Atlas.link,Atlas.span,Atlas.commute,Atlas.order,Atlas.fromA,Atlas.fromB,Dawn.Slide.step,Dawn.Slide.bend,Dawn.Slide.toll]

#print axioms older

theorem checkedValley :
    let t := tiny 123/64
    Fits (2578*t) (102*t) (923/10*t) (109198/100*t)
      ⟨74311*t,17252*t,7590*t,103085*t,258269*t,387886*t,205736*t⟩ (1412926*t) := by
  norm_num [Fits,Solar.Invoice.totalRate,Solar.Invoice.fullRate,North.extra,Solar.Invoice.baseRate,Fare.shearRate,Atlas.rateTip,
    Ledger.load,Ledger.path,tiny,Dawn.Invoice.lampRate,Dawn.Invoice.pairRate,Dawn.Invoice.plainRate,Dawn.Slide.charge,Dawn.Slide.mean,Dawn.Slide.flatMean,
    Dawn.Slide.flatBase,Atlas.first,Atlas.second,Atlas.arm,Atlas.link,Atlas.span,Atlas.commute,Atlas.order,Atlas.fromA,Atlas.fromB,Dawn.Slide.step,Dawn.Slide.bend,Dawn.Slide.toll]

#print axioms checkedValley

end MIPStar.Connes.Phase3Obstruction.Sundial
