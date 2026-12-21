import Connes.ATCutMass.Channel
import Connes.ATCutMassFit.SixBudget

/-! Generated from ATCutMassFit/render.py using the new k = 57 budget. -/
namespace MIPStar.Connes.Phase3Obstruction.Mass57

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

private theorem prefixPath : Path (tiny 9) (tiny 57) (3467*tiny 41) ((1/128)*(tiny 57)^2/(tiny 71)) 6 (421*tiny 15) (2495*tiny 58) ((5434751/5)*tiny 26) := by
  have h0 : Launch (tiny 9) (tiny 57) (3467*tiny 41) ((1/128)*(tiny 57)^2/(tiny 71)) (25*tiny 11) (7003*tiny 55) (2899*tiny 19) := by
    constructor <;> norm_num [tiny,CommonCut.w,growth]
  have h1 : Step (tiny 9) (tiny 57) (7003*tiny 55) (tiny 11) (4285*tiny 62) (1751*tiny 22) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h2 : Step (tiny 9) (tiny 57) (4285*tiny 62) (tiny 15) (1185*tiny 58) (2143*tiny 26) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h3 : Step (tiny 9) (tiny 57) (1185*tiny 58) (tiny 16) (7051*tiny 58) (4741*tiny 24) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h4 : Step (tiny 9) (tiny 57) (7051*tiny 58) (tiny 16) (1075*tiny 54) (1763*tiny 20) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h5 : Step (tiny 9) (tiny 57) (1075*tiny 54) (tiny 15) (4749*tiny 57) (4301*tiny 21) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h6 : Step (tiny 9) (tiny 57) (4749*tiny 57) (tiny 14) (2495*tiny 58) (2375*tiny 22) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have p := (((((((Path.first h0).step h1 (by norm_num [tiny,growth])).step h2 (by norm_num [tiny,growth])).step h3 (by norm_num [tiny,growth])).step h4 (by norm_num [tiny,growth])).step h5 (by norm_num [tiny,growth])).step h6 (by norm_num [tiny,growth]))
  convert p using 1 <;> norm_num [tiny]

private theorem broadPath :
    BroadClip.Path (tiny 57) (2^26) (7999*tiny 106) (row (tiny 9)) (3617*tiny 61) (((5434751/5)*tiny 26)+(4991*tiny 26)) 0 (1323*tiny 84) (272991*tiny 24) := by
  have h0 : BroadClip.Step (tiny 57) (2^26) (7999*tiny 106) ((1536/5)*tiny 0) (3617*tiny 61) ((2729853/5)*tiny 25) 0 ((3072/5)*tiny 0) (1453*tiny 77) (136493*tiny 23) (625*tiny 72) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have h1 : BroadClip.Step (tiny 57) (2^26) (7999*tiny 106) ((3072/5)*tiny 0) (1453*tiny 77) (136493*tiny 23) (625*tiny 72) ((6144/5)*tiny 0) (2605*tiny 86) (272987*tiny 24) (4375*tiny 73) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have h2 : BroadClip.Step (tiny 57) (2^26) (7999*tiny 106) ((6144/5)*tiny 0) (2605*tiny 86) (272987*tiny 24) (4375*tiny 73) ((12288/5)*tiny 0) (1749*tiny 89) (68247*tiny 22) (3047*tiny 71) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have he : BroadClip.Last (tiny 57) (2^26) (7999*tiny 106) ((12288/5)*tiny 0) (1749*tiny 89) (68247*tiny 22) (3047*tiny 71) (1323*tiny 84) (272991*tiny 24) (3679*tiny 47) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.peak,BroadClip.remaining,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have p := (BroadClip.Path.more h0 (BroadClip.Path.more h1 (BroadClip.Path.more h2 (BroadClip.Path.last he))))
  convert p using 1 <;> norm_num [tiny,row]

private theorem endPath :
    Tail (tiny 9) (tiny 57) (2^26) (421*tiny 15) (2495*tiny 58) ((5434751/5)*tiny 26) (1085*tiny 16) (1323*tiny 84) (272991*tiny 24) (tiny 13) (3617*tiny 61) (4991*tiny 26) (2921*tiny 6) (7999*tiny 106) := by
  constructor
  · constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  all_goals first | exact broadPath | norm_num [tiny,imageBound,row,growth]

theorem coverTargets : Targets (tiny 9) (tiny 57) (3467*tiny 41) ((1/128)*(tiny 57)^2/(tiny 71)) (237*tiny 17) (1323*tiny 84) (2347*tiny 86) (5*tiny 22) (2^26) := by
  refine ⟨by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],_,_,_,_,_,_,_,_,_,_,(1405/4096),prefixPath,endPath,by norm_num [tiny,missing],by norm_num [tiny],by norm_num,by norm_num [tiny],?_,by norm_num [tiny]⟩
  constructor <;> norm_num [tiny]

theorem coverSchedule :
    ATCutMass.Schedule (tiny 9) (tiny 57) (3467*tiny 41) (tiny 71) ((1/128)*(tiny 57)^2/(tiny 71)) := by
  constructor
  · constructor <;> norm_num [tiny,Wide.lam,CommonCut.w]
  norm_num [tiny,Wide.lam]

theorem cover {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d)
    {x : ℝ} (g : Heat.Paired U x) (hb : x ≤ tiny 57) :
    ∃ n m, Nonempty (Stacked U (237*tiny 17) (1323*tiny 84) (5*tiny 22/256) (FullCap.price d m (2347*tiny 86)) n m) :=
  conditioned U g hb (fun f k => ATCutMass.quality f k (by norm_num [tiny]) (by norm_num [tiny] : (1/2:ℝ)^86 ≤ (tiny 71)) (by norm_num [tiny] : (tiny 71) ≤ (1/2:ℝ)^70)) coverSchedule coverTargets

end MIPStar.Connes.Phase3Obstruction.Mass57
