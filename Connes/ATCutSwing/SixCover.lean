module

public import Connes.ATCutCost.Channel
public import Connes.ATCutCredit.Repair

@[expose] public section
/-! The narrow prefix, broad tail and final occupied column. -/
namespace MIPStar.Connes.ATCutSwing.Six

open ThomGame.Analysis Ramp
open HalfStack (Stacked)
open HighStart (Launch)
open SlopeCut (Step)
open SchurCut (Path)
open BroadClip (Tail)
open ATCutCost (Targets conditioned)
open Climb (imageBound row)
open Crown (tiny)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 800000

private theorem prefixPath : Path (tiny 11) (tiny 61) (4577*tiny 43) ((1/128)*(tiny 61)^2/(tiny 75)) 6 (487*tiny 15) (5035*tiny 65) (14869727*tiny 33) := by
  have h0 : Launch (tiny 11) (tiny 61) (4577*tiny 43) ((1/128)*(tiny 61)^2/(tiny 75)) (225*tiny 14) (6235*tiny 57) (7265*tiny 24) := by
    constructor <;> norm_num [tiny,CommonCut.w,growth]
  have h1 : Step (tiny 11) (tiny 61) (6235*tiny 57) (tiny 10) (2859*tiny 67) (1559*tiny 25) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h2 : Step (tiny 11) (tiny 61) (2859*tiny 67) (tiny 15) (1369*tiny 64) (5719*tiny 33) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h3 : Step (tiny 11) (tiny 61) (1369*tiny 64) (tiny 16) (3789*tiny 63) (5477*tiny 30) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h4 : Step (tiny 11) (tiny 61) (3789*tiny 63) (tiny 16) (2229*tiny 61) (7579*tiny 28) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h5 : Step (tiny 11) (tiny 61) (2229*tiny 61) (tiny 15) (4835*tiny 63) (4459*tiny 27) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h6 : Step (tiny 11) (tiny 61) (4835*tiny 63) (tiny 14) (5035*tiny 65) (1209*tiny 27) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have p := (((((((Path.first h0).step h1 (by norm_num [tiny,growth])).step h2 (by norm_num [tiny,growth])).step h3 (by norm_num [tiny,growth])).step h4 (by norm_num [tiny,growth])).step h5 (by norm_num [tiny,growth])).step h6 (by norm_num [tiny,growth]))
  convert p using 1 <;> norm_num [tiny]

private theorem broadPath :
    BroadClip.Path (tiny 61) (2^26) (5195*tiny 111) (row (tiny 11)) (7267*tiny 68) ((14869727*tiny 33)+(1259*tiny 30)) 0 (3391*tiny 91) (232503*tiny 27) := by
  have h0 : BroadClip.Step (tiny 61) (2^26) (5195*tiny 111) ((6144/5)*tiny 0) (7267*tiny 68) (14879799*tiny 33) 0 ((12288/5)*tiny 0) (2913*tiny 84) (232497*tiny 27) (3247*tiny 80) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have h1 : BroadClip.Step (tiny 61) (2^26) (5195*tiny 111) ((12288/5)*tiny 0) (2913*tiny 84) (232497*tiny 27) (3247*tiny 80) ((24576/5)*tiny 0) (163*tiny 88) (464995*tiny 28) (5683*tiny 79) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have h2 : BroadClip.Step (tiny 61) (2^26) (5195*tiny 111) ((24576/5)*tiny 0) (163*tiny 88) (464995*tiny 28) (5683*tiny 79) ((49152/5)*tiny 0) (875*tiny 94) (116249*tiny 26) (1979*tiny 76) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have he : BroadClip.Last (tiny 61) (2^26) (5195*tiny 111) ((49152/5)*tiny 0) (875*tiny 94) (116249*tiny 26) (1979*tiny 76) (3391*tiny 91) (232503*tiny 27) (4193*tiny 51) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.peak,BroadClip.remaining,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have p := (BroadClip.Path.more h0 (BroadClip.Path.more h1 (BroadClip.Path.more h2 (BroadClip.Path.last he))))
  convert p using 1 <;> norm_num [tiny,row]

private theorem endPath :
    Tail (tiny 11) (tiny 61) (2^26) (487*tiny 15) (5035*tiny 65) (14869727*tiny 33) (953*tiny 16) (3391*tiny 91) (232503*tiny 27) (tiny 13) (7267*tiny 68) (1259*tiny 30) (3329*tiny 6) (5195*tiny 111) := by
  constructor
  · constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  all_goals first | exact broadPath | norm_num [tiny,imageBound,row,growth]

theorem coverTargets : Targets (tiny 11) (tiny 61) (4577*tiny 43) ((1/128)*(tiny 61)^2/(tiny 75)) (6459*tiny 25) (3391*tiny 91) (5439*tiny 93) (5*tiny 22) (2^26) := by
  refine ⟨by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],_,_,_,_,_,_,_,_,_,_,(1405/4096),prefixPath,endPath,by norm_num [tiny,missing],by norm_num [tiny],by norm_num,by norm_num [tiny],?_,by norm_num [tiny]⟩
  constructor <;> norm_num [tiny]

theorem coverSchedule :
    SchurCut.Schedule (tiny 11) (tiny 61) (4577*tiny 43) (tiny 75) ((1/128)*(tiny 61)^2/(tiny 75)) := by
  constructor
  · constructor <;> norm_num [tiny,Wide.lam,CommonCut.w]
  norm_num [tiny,Wide.lam]

theorem cover {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d)
    {x : ℝ} (g : Heat.Paired U x) (hb : x ≤ tiny 61) :
    ∃ n m, Nonempty (Stacked U (6459*tiny 25) (3391*tiny 91) (5*tiny 22/256) (FullCap.price d m (5439*tiny 93)) n m) :=
  conditioned U g hb (fun f => ATCutCredit.quality f (by norm_num [tiny]) (by norm_num [tiny] : (1/2:ℝ)^86 ≤ (tiny 75)) (by norm_num [tiny] : (tiny 75) ≤ (1/2:ℝ)^70)) coverSchedule coverTargets

end MIPStar.Connes.ATCutSwing.Six
