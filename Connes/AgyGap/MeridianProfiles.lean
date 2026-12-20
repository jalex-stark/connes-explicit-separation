import Connes.Phase3Obstruction.MeridianResult

namespace MIPStar.Connes.AgyGap.Meridian
open Phase3Obstruction Phase3Obstruction.Meridian
open AltPort Crown Weighted Hinge
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem carinaTight :
    let t := tiny 123/(24494/1000)
    Fits 14 (2578*t) (102*t) (923/10*t) (109198/100*t)
      ⟨74311*t,17252*t,7590*t,103085*t,102944*t,189166*t,205736*t⟩ (1412926*t) := by
  norm_num [Fits,Arc.totalRate,Arc.subtotal,Arc.numerals.1,Arc.numerals.2,Arc.fullRate,North.extra,Arc.baseRate,Arc.shearRate,Atlas.rateTip,
    Ledger.load,Ledger.path,tiny,Arc.lampRate,Arc.pairRate,Arc.plainRate,Dawn.Slide.charge,Dawn.Slide.mean,Dawn.Slide.flatMean,
    Dawn.Slide.flatBase,Atlas.first,Atlas.second,Atlas.arm,Atlas.link,Atlas.span,Atlas.commute,Atlas.order,Atlas.fromA,Atlas.fromB,Dawn.Slide.step,Dawn.Slide.bend,Dawn.Slide.toll]

#print axioms carinaTight

theorem tropic :
    let t := tiny 123/(179113/10)
    Fits 5 (1225205*t) (248299*t) (248299*t) (1225205*t)
      ⟨2496768*t,13741936*t,2496768*t,11732456*t,41746067*t,55768516*t,53623309*t⟩ (340252340*t) := by
  norm_num [Fits,Arc.totalRate,Arc.subtotal,Arc.numerals.1,Arc.numerals.2,Arc.fullRate,North.extra,Arc.baseRate,Arc.shearRate,Atlas.rateTip,
    Ledger.load,Ledger.path,tiny,Arc.lampRate,Arc.pairRate,Arc.plainRate,Dawn.Slide.charge,Dawn.Slide.mean,Dawn.Slide.flatMean,
    Dawn.Slide.flatBase,Atlas.first,Atlas.second,Atlas.arm,Atlas.link,Atlas.span,Atlas.commute,Atlas.order,Atlas.fromA,Atlas.fromB,Dawn.Slide.step,Dawn.Slide.bend,Dawn.Slide.toll]

#print axioms tropic

theorem folded :
    let t := tiny 123/(2271/1000)
    Fits 6 (161*t) (109*t) (4118/100*t) (4118/100*t)
      ⟨9482*t,2638*t,962*t,2444*t,7402*t,8594*t,8486*t⟩ (44109*t) := by
  norm_num [Fits,Arc.totalRate,Arc.subtotal,Arc.numerals.1,Arc.numerals.2,Arc.fullRate,North.extra,Arc.baseRate,Arc.shearRate,Atlas.rateTip,
    Ledger.load,Ledger.path,tiny,Arc.lampRate,Arc.pairRate,Arc.plainRate,Dawn.Slide.charge,Dawn.Slide.mean,Dawn.Slide.flatMean,
    Dawn.Slide.flatBase,Atlas.first,Atlas.second,Atlas.arm,Atlas.link,Atlas.span,Atlas.commute,Atlas.order,Atlas.fromA,Atlas.fromB,Dawn.Slide.step,Dawn.Slide.bend,Dawn.Slide.toll]

#print axioms folded
end MIPStar.Connes.AgyGap.Meridian
