import Deprecated.Connes.ATCutMassFit.Smoother

/-! Generated from ATCutMassFit/render.py using the new k = 67 budget. -/
namespace MIPStar.Connes.Phase3Obstruction.Mass67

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

private theorem prefixPath : Path (7*tiny 18) (tiny 67) (7927*tiny 48) ((1/128)*(tiny 67)^2/(tiny 83)) 6 (673*tiny 15) (8005*tiny 74) ((54200273/5)*tiny 37) := by
  have h0 : Launch (7*tiny 18) (tiny 67) (7927*tiny 48) ((1/128)*(tiny 67)^2/(tiny 83)) (325*tiny 14) (1241*tiny 57) (1197*tiny 26) := by
    constructor <;> norm_num [tiny,CommonCut.w,growth]
  have h1 : Step (7*tiny 18) (tiny 67) (1241*tiny 57) (tiny 11) (7713*tiny 72) (4965*tiny 28) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h2 : Step (7*tiny 18) (tiny 67) (7713*tiny 72) (tiny 14) (601*tiny 70) (3857*tiny 37) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h3 : Step (7*tiny 18) (tiny 67) (601*tiny 70) (tiny 15) (7591*tiny 73) (4809*tiny 38) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h4 : Step (7*tiny 18) (tiny 67) (7591*tiny 73) (tiny 15) (4769*tiny 72) (949*tiny 35) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h5 : Step (7*tiny 18) (tiny 67) (4769*tiny 72) (tiny 15) (2673*tiny 71) (2385*tiny 36) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h6 : Step (7*tiny 18) (tiny 67) (2673*tiny 71) (tiny 14) (8005*tiny 74) (5347*tiny 38) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have p := (((((((Path.first h0).step h1 (by norm_num [tiny,growth])).step h2 (by norm_num [tiny,growth])).step h3 (by norm_num [tiny,growth])).step h4 (by norm_num [tiny,growth])).step h5 (by norm_num [tiny,growth])).step h6 (by norm_num [tiny,growth]))
  convert p using 1 <;> norm_num [tiny]

private theorem broadPath :
    BroadClip.Path (tiny 67) (2^26) (4037*tiny 117) (row (7*tiny 18)) (3463*tiny 75) (((54200273/5)*tiny 37)+(4003*tiny 40)) 0 (5115*tiny 98) (338845*tiny 32) := by
  have h0 : BroadClip.Step (tiny 67) (2^26) (4037*tiny 117) ((786432/35)*tiny 0) (3463*tiny 75) ((433622199/5)*tiny 40) 0 ((1572864/35)*tiny 0) (95*tiny 87) (21173*tiny 28) (5047*tiny 87) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have h1 : BroadClip.Step (tiny 67) (2^26) (4037*tiny 117) ((1572864/35)*tiny 0) (95*tiny 87) (21173*tiny 28) (5047*tiny 87) ((3145728/35)*tiny 0) (5697*tiny 101) (338769*tiny 32) (69*tiny 79) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have h2 : BroadClip.Step (tiny 67) (2^26) (4037*tiny 117) ((3145728/35)*tiny 0) (5697*tiny 101) (338769*tiny 32) (69*tiny 79) ((6291456/35)*tiny 0) (3911*tiny 104) (169385*tiny 31) (6151*tiny 84) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have he : BroadClip.Last (tiny 67) (2^26) (4037*tiny 117) ((6291456/35)*tiny 0) (3911*tiny 104) (169385*tiny 31) (6151*tiny 84) (5115*tiny 98) (338845*tiny 32) (6915*tiny 57) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.peak,BroadClip.remaining,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have p := (BroadClip.Path.more h0 (BroadClip.Path.more h1 (BroadClip.Path.more h2 (BroadClip.Path.last he))))
  convert p using 1 <;> norm_num [tiny,row]

private theorem endPath :
    Tail (7*tiny 18) (tiny 67) (2^26) (673*tiny 15) (8005*tiny 74) ((54200273/5)*tiny 37) (581*tiny 16) (5115*tiny 98) (338845*tiny 32) (tiny 13) (3463*tiny 75) (4003*tiny 40) (2745*tiny 5) (4037*tiny 117) := by
  constructor
  · constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  all_goals first | exact broadPath | norm_num [tiny,imageBound,row,growth]

theorem coverTargets : Targets (7*tiny 18) (tiny 67) (7927*tiny 48) ((1/128)*(tiny 67)^2/(tiny 83)) (4707*tiny 29) (5115*tiny 98) (3143*tiny 99) (5*tiny 22) (2^26) := by
  refine ⟨by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],_,_,_,_,_,_,_,_,_,_,(1405/4096),prefixPath,endPath,by norm_num [tiny,missing],by norm_num [tiny],by norm_num,by norm_num [tiny],?_,by norm_num [tiny]⟩
  constructor <;> norm_num [tiny]

theorem coverSchedule :
    ATCutMass.Schedule (7*tiny 18) (tiny 67) (7927*tiny 48) (tiny 83) ((1/128)*(tiny 67)^2/(tiny 83)) := by
  constructor
  · constructor <;> norm_num [tiny,Wide.lam,CommonCut.w]
  norm_num [tiny,Wide.lam]

theorem cover {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d)
    {x : ℝ} (g : Heat.Paired U x) (hb : x ≤ tiny 67) :
    ∃ n m, Nonempty (Stacked U (4707*tiny 29) (5115*tiny 98) (5*tiny 22/256) (FullCap.price d m (3143*tiny 99)) n m) :=
  conditioned U g hb (fun f k => ATCutMass.quality f k (by norm_num [tiny]) (by norm_num [tiny] : (1/2:ℝ)^86 ≤ (tiny 83)) (by norm_num [tiny] : (tiny 83) ≤ (1/2:ℝ)^70)) coverSchedule coverTargets

end MIPStar.Connes.Phase3Obstruction.Mass67
