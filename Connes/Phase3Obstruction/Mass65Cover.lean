import Connes.ATCutMass.Channel
import Connes.ATCutMassFit.SixBudget

/-! Generated from ATCutMassFit/render.py using the new k = 65 budget. -/
namespace MIPStar.Connes.Phase3Obstruction.Mass65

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

private theorem prefixPath : Path (5*tiny 16) (tiny 65) (1387*tiny 44) ((1/128)*(tiny 65)^2/(tiny 80)) 6 (373*tiny 14) (2157*tiny 69) ((15016343/5)*tiny 34) := by
  have h0 : Launch (5*tiny 16) (tiny 65) (1387*tiny 44) ((1/128)*(tiny 65)^2/(tiny 80)) (725*tiny 15) (3123*tiny 58) (1213*tiny 25) := by
    constructor <;> norm_num [tiny,CommonCut.w,growth]
  have h1 : Step (5*tiny 16) (tiny 65) (3123*tiny 58) (tiny 11) (5119*tiny 70) (6247*tiny 28) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h2 : Step (5*tiny 16) (tiny 65) (5119*tiny 70) (tiny 15) (6553*tiny 70) (5*tiny 25) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h3 : Step (5*tiny 16) (tiny 65) (6553*tiny 70) (tiny 16) (5243*tiny 68) (3277*tiny 33) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h4 : Step (5*tiny 16) (tiny 65) (5243*tiny 68) (tiny 16) (2345*tiny 66) (1311*tiny 30) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h5 : Step (5*tiny 16) (tiny 65) (2345*tiny 66) (tiny 15) (1109*tiny 66) (4691*tiny 32) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h6 : Step (5*tiny 16) (tiny 65) (1109*tiny 66) (tiny 14) (2157*tiny 69) (4437*tiny 34) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have p := (((((((Path.first h0).step h1 (by norm_num [tiny,growth])).step h2 (by norm_num [tiny,growth])).step h3 (by norm_num [tiny,growth])).step h4 (by norm_num [tiny,growth])).step h5 (by norm_num [tiny,growth])).step h6 (by norm_num [tiny,growth]))
  convert p using 1 <;> norm_num [tiny]

private theorem broadPath :
    BroadClip.Path (tiny 65) (2^26) (2545*tiny 113) (row (5*tiny 16)) (47*tiny 66) (((15016343/5)*tiny 34)+(4315*tiny 37)) 0 (25*tiny 87) (93887*tiny 29) := by
  have h0 : BroadClip.Step (tiny 65) (2^26) (2545*tiny 113) ((196608/25)*tiny 0) (47*tiny 66) ((120152319/5)*tiny 37) 0 ((393216/25)*tiny 0) (4741*tiny 90) (93869*tiny 29) (6363*tiny 84) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have h1 : BroadClip.Step (tiny 65) (2^26) (2545*tiny 113) ((393216/25)*tiny 0) (4741*tiny 90) (93869*tiny 29) (6363*tiny 84) ((786432/25)*tiny 0) (4209*tiny 98) (375477*tiny 31) (87*tiny 76) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have h2 : BroadClip.Step (tiny 65) (2^26) (2545*tiny 113) ((786432/25)*tiny 0) (4209*tiny 98) (375477*tiny 31) (87*tiny 76) ((1572864/25)*tiny 0) (5625*tiny 102) (187739*tiny 30) (1939*tiny 79) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have he : BroadClip.Last (tiny 65) (2^26) (2545*tiny 113) ((1572864/25)*tiny 0) (5625*tiny 102) (187739*tiny 30) (1939*tiny 79) (25*tiny 87) (93887*tiny 29) (4641*tiny 54) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.peak,BroadClip.remaining,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have p := (BroadClip.Path.more h0 (BroadClip.Path.more h1 (BroadClip.Path.more h2 (BroadClip.Path.last he))))
  convert p using 1 <;> norm_num [tiny,row]

private theorem endPath :
    Tail (5*tiny 16) (tiny 65) (2^26) (373*tiny 14) (2157*tiny 69) ((15016343/5)*tiny 34) (435*tiny 16) (25*tiny 87) (93887*tiny 29) (tiny 13) (47*tiny 66) (4315*tiny 37) (921*tiny 3) (2545*tiny 113) := by
  constructor
  · constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  all_goals first | exact broadPath | norm_num [tiny,imageBound,row,growth]

theorem coverTargets : Targets (5*tiny 16) (tiny 65) (1387*tiny 44) ((1/128)*(tiny 65)^2/(tiny 80)) (163*tiny 23) (25*tiny 87) (1805*tiny 95) (5*tiny 22) (2^26) := by
  refine ⟨by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],_,_,_,_,_,_,_,_,_,_,(1405/4096),prefixPath,endPath,by norm_num [tiny,missing],by norm_num [tiny],by norm_num,by norm_num [tiny],?_,by norm_num [tiny]⟩
  constructor <;> norm_num [tiny]

theorem coverSchedule :
    ATCutMass.Schedule (5*tiny 16) (tiny 65) (1387*tiny 44) (tiny 80) ((1/128)*(tiny 65)^2/(tiny 80)) := by
  constructor
  · constructor <;> norm_num [tiny,Wide.lam,CommonCut.w]
  norm_num [tiny,Wide.lam]

theorem cover {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d)
    {x : ℝ} (g : Heat.Paired U x) (hb : x ≤ tiny 65) :
    ∃ n m, Nonempty (Stacked U (163*tiny 23) (25*tiny 87) (5*tiny 22/256) (FullCap.price d m (1805*tiny 95)) n m) :=
  conditioned U g hb (fun f k => ATCutMass.quality f k (by norm_num [tiny]) (by norm_num [tiny] : (1/2:ℝ)^86 ≤ (tiny 80)) (by norm_num [tiny] : (tiny 80) ≤ (1/2:ℝ)^70)) coverSchedule coverTargets

end MIPStar.Connes.Phase3Obstruction.Mass65
