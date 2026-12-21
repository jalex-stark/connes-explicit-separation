import Connes.ATCutMass.Channel
import Connes.ATCutMassFit.SixBudget

/-! Generated from ATCutMassFit/render.py using the new k = 62 budget. -/
namespace MIPStar.Connes.Phase3Obstruction.Mass62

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

private theorem prefixPath : Path (5*tiny 14) (tiny 62) (1387*tiny 42) ((1/128)*(tiny 62)^2/(tiny 76)) 6 (671*tiny 15) (4183*tiny 66) ((30557421/5)*tiny 33) := by
  have h0 : Launch (5*tiny 14) (tiny 62) (1387*tiny 42) ((1/128)*(tiny 62)^2/(tiny 76)) (325*tiny 14) (3475*tiny 57) (1353*tiny 23) := by
    constructor <;> norm_num [tiny,CommonCut.w,growth]
  have h1 : Step (5*tiny 14) (tiny 62) (3475*tiny 57) (tiny 11) (1909*tiny 66) (6951*tiny 27) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h2 : Step (5*tiny 14) (tiny 62) (1909*tiny 66) (tiny 15) (2001*tiny 65) (7637*tiny 33) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h3 : Step (5*tiny 14) (tiny 62) (2001*tiny 65) (tiny 16) (2049*tiny 63) (8005*tiny 31) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h4 : Step (5*tiny 14) (tiny 62) (2049*tiny 63) (tiny 16) (2073*tiny 62) (4099*tiny 28) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h5 : Step (5*tiny 14) (tiny 62) (2073*tiny 62) (tiny 15) (4171*tiny 64) (4147*tiny 28) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h6 : Step (5*tiny 14) (tiny 62) (4171*tiny 64) (tiny 14) (4183*tiny 66) (1043*tiny 28) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have p := (((((((Path.first h0).step h1 (by norm_num [tiny,growth])).step h2 (by norm_num [tiny,growth])).step h3 (by norm_num [tiny,growth])).step h4 (by norm_num [tiny,growth])).step h5 (by norm_num [tiny,growth])).step h6 (by norm_num [tiny,growth]))
  convert p using 1 <;> norm_num [tiny]

private theorem broadPath :
    BroadClip.Path (tiny 62) (2^26) (2787*tiny 110) (row (5*tiny 14)) (1481*tiny 67) (((30557421/5)*tiny 33)+(523*tiny 30)) 0 (7067*tiny 92) (191129*tiny 28) := by
  have h0 : BroadClip.Step (tiny 62) (2^26) (2787*tiny 110) ((49152/25)*tiny 0) (1481*tiny 67) ((30578341/5)*tiny 33) 0 ((98304/25)*tiny 0) (4705*tiny 86) (191115*tiny 28) (871*tiny 78) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have h1 : BroadClip.Step (tiny 62) (2^26) (2787*tiny 110) ((98304/25)*tiny 0) (4705*tiny 86) (191115*tiny 28) (871*tiny 78) ((196608/25)*tiny 0) (4193*tiny 94) (382231*tiny 29) (6097*tiny 79) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have h2 : BroadClip.Step (tiny 62) (2^26) (2787*tiny 110) ((196608/25)*tiny 0) (4193*tiny 94) (382231*tiny 29) (6097*tiny 79) ((393216/25)*tiny 0) (2807*tiny 97) (47779*tiny 26) (4247*tiny 77) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have he : BroadClip.Last (tiny 62) (2^26) (2787*tiny 110) ((393216/25)*tiny 0) (2807*tiny 97) (47779*tiny 26) (4247*tiny 77) (7067*tiny 92) (191129*tiny 28) (1717*tiny 50) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.peak,BroadClip.remaining,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have p := (BroadClip.Path.more h0 (BroadClip.Path.more h1 (BroadClip.Path.more h2 (BroadClip.Path.last he))))
  convert p using 1 <;> norm_num [tiny,row]

private theorem endPath :
    Tail (5*tiny 14) (tiny 62) (2^26) (671*tiny 15) (4183*tiny 66) ((30557421/5)*tiny 33) (585*tiny 16) (7067*tiny 92) (191129*tiny 28) (tiny 13) (1481*tiny 67) (523*tiny 30) (1363*tiny 4) (2787*tiny 110) := by
  constructor
  · constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  all_goals first | exact broadPath | norm_num [tiny,imageBound,row,growth]

theorem coverTargets : Targets (5*tiny 14) (tiny 62) (1387*tiny 42) ((1/128)*(tiny 62)^2/(tiny 76)) (2655*tiny 25) (7067*tiny 92) (4353*tiny 93) (5*tiny 22) (2^26) := by
  refine ⟨by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],_,_,_,_,_,_,_,_,_,_,(1405/4096),prefixPath,endPath,by norm_num [tiny,missing],by norm_num [tiny],by norm_num,by norm_num [tiny],?_,by norm_num [tiny]⟩
  constructor <;> norm_num [tiny]

theorem coverSchedule :
    ATCutMass.Schedule (5*tiny 14) (tiny 62) (1387*tiny 42) (tiny 76) ((1/128)*(tiny 62)^2/(tiny 76)) := by
  constructor
  · constructor <;> norm_num [tiny,Wide.lam,CommonCut.w]
  norm_num [tiny,Wide.lam]

theorem cover {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d)
    {x : ℝ} (g : Heat.Paired U x) (hb : x ≤ tiny 62) :
    ∃ n m, Nonempty (Stacked U (2655*tiny 25) (7067*tiny 92) (5*tiny 22/256) (FullCap.price d m (4353*tiny 93)) n m) :=
  conditioned U g hb (fun f k => ATCutMass.quality f k (by norm_num [tiny]) (by norm_num [tiny] : (1/2:ℝ)^86 ≤ (tiny 76)) (by norm_num [tiny] : (tiny 76) ≤ (1/2:ℝ)^70)) coverSchedule coverTargets

end MIPStar.Connes.Phase3Obstruction.Mass62
