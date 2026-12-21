import Connes.ATCutMass.Channel
import Deprecated.Connes.JointTest.Seed
import Deprecated.Connes.SlopeCut.Path
import Deprecated.Connes.ThermalPotential
import Deprecated.Connes.FreshGap.Retrieval
import Deprecated.Connes.ProbeWindow.Repair
import Deprecated.Connes.BroadClip.Leak

/-! The narrow prefix, broad tail and final occupied column. -/
namespace MIPStar.Connes.ATCutMassFit.Six

open AltPort Ramp
open HalfStack (Stacked)
open HighStart (Launch)
open SlopeCut (Step)
open ATCutMass (Path)
open BroadClip (Tail)
open ATCutMass (Targets conditioned)
open Climb (imageBound row)
open Crown (tiny)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 800000

private theorem prefixPath : Path (35*tiny 15) (tiny 60) (1585*tiny 41) ((1/128)*(tiny 60)^2/(tiny 73)) 6 (437*tiny 15) (2281*tiny 63) ((25071743/5)*tiny 31) := by
  have h0 : Launch (35*tiny 15) (tiny 60) (1585*tiny 41) ((1/128)*(tiny 60)^2/(tiny 73)) (25*tiny 11) (6403*tiny 57) (4651*tiny 23) := by
    constructor <;> norm_num [tiny,CommonCut.w,growth]
  have h1 : Step (35*tiny 15) (tiny 60) (6403*tiny 57) (tiny 10) (7835*tiny 68) (1601*tiny 25) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h2 : Step (35*tiny 15) (tiny 60) (7835*tiny 68) (tiny 15) (2167*tiny 64) (1959*tiny 31) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h3 : Step (35*tiny 15) (tiny 60) (2167*tiny 64) (tiny 16) (3223*tiny 62) (4335*tiny 29) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h4 : Step (35*tiny 15) (tiny 60) (3223*tiny 62) (tiny 16) (3931*tiny 61) (6447*tiny 27) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h5 : Step (35*tiny 15) (tiny 60) (3931*tiny 61) (tiny 15) (4341*tiny 62) (7863*tiny 27) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h6 : Step (35*tiny 15) (tiny 60) (4341*tiny 62) (tiny 14) (2281*tiny 63) (2171*tiny 27) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have p := (((((((Path.first h0).step h1 (by norm_num [tiny,growth])).step h2 (by norm_num [tiny,growth])).step h3 (by norm_num [tiny,growth])).step h4 (by norm_num [tiny,growth])).step h5 (by norm_num [tiny,growth])).step h6 (by norm_num [tiny,growth]))
  convert p using 1 <;> norm_num [tiny]

private theorem broadPath :
    BroadClip.Path (tiny 60) (2^26) (7769*tiny 111) (row (35*tiny 15)) (3307*tiny 66) (((25071743/5)*tiny 31)+(4563*tiny 31)) 0 (5123*tiny 91) (313689*tiny 27) := by
  have h0 : BroadClip.Step (tiny 60) (2^26) (7769*tiny 111) ((98304/175)*tiny 0) (3307*tiny 66) ((12547279/5)*tiny 30) 0 ((196608/175)*tiny 0) (2657*tiny 83) (156841*tiny 26) (607*tiny 77) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have h1 : BroadClip.Step (tiny 60) (2^26) (7769*tiny 111) ((196608/175)*tiny 0) (2657*tiny 83) (156841*tiny 26) (607*tiny 77) ((393216/175)*tiny 0) (1191*tiny 90) (313683*tiny 27) (4249*tiny 78) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have h2 : BroadClip.Step (tiny 60) (2^26) (7769*tiny 111) ((393216/175)*tiny 0) (1191*tiny 90) (313683*tiny 27) (4249*tiny 78) ((786432/175)*tiny 0) (6397*tiny 96) (78421*tiny 25) (5919*tiny 77) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have he : BroadClip.Last (tiny 60) (2^26) (7769*tiny 111) ((786432/175)*tiny 0) (6397*tiny 96) (78421*tiny 25) (5919*tiny 77) (5123*tiny 91) (313689*tiny 27) (237*tiny 46) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.peak,BroadClip.remaining,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have p := (BroadClip.Path.more h0 (BroadClip.Path.more h1 (BroadClip.Path.more h2 (BroadClip.Path.last he))))
  convert p using 1 <;> norm_num [tiny,row]

private theorem endPath :
    Tail (35*tiny 15) (tiny 60) (2^26) (437*tiny 15) (2281*tiny 63) ((25071743/5)*tiny 31) (1053*tiny 16) (5123*tiny 91) (313689*tiny 27) (tiny 13) (3307*tiny 66) (4563*tiny 31) (6021*tiny 7) (7769*tiny 111) := by
  constructor
  · constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  all_goals first | exact broadPath | norm_num [tiny,imageBound,row,growth]

theorem coverTargets : Targets (35*tiny 15) (tiny 60) (1585*tiny 41) ((1/128)*(tiny 60)^2/(tiny 73)) (4357*tiny 24) (5123*tiny 91) (2217*tiny 91) (5*tiny 22) (2^26) := by
  refine ⟨by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],_,_,_,_,_,_,_,_,_,_,(1405/4096),prefixPath,endPath,by norm_num [tiny,missing],by norm_num [tiny],by norm_num,by norm_num [tiny],?_,by norm_num [tiny]⟩
  constructor <;> norm_num [tiny]

theorem coverSchedule :
    ATCutMass.Schedule (35*tiny 15) (tiny 60) (1585*tiny 41) (tiny 73) ((1/128)*(tiny 60)^2/(tiny 73)) := by
  constructor
  · constructor <;> norm_num [tiny,Wide.lam,CommonCut.w]
  norm_num [tiny,Wide.lam]

theorem cover {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d)
    {x : ℝ} (g : Heat.Paired U x) (hb : x ≤ tiny 60) :
    ∃ n m, Nonempty (Stacked U (4357*tiny 24) (5123*tiny 91) (5*tiny 22/256) (FullCap.price d m (2217*tiny 91)) n m) :=
  conditioned U g hb (fun f k => ATCutMass.quality f k (by norm_num [tiny]) (by norm_num [tiny] : (1/2:ℝ)^86 ≤ (tiny 73)) (by norm_num [tiny] : (tiny 73) ≤ (1/2:ℝ)^70)) coverSchedule coverTargets

end MIPStar.Connes.ATCutMassFit.Six
