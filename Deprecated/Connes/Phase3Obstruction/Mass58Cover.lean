import Deprecated.Connes.ATCutMassFit.Smoother

/-! Generated from ATCutMassFit/render.py using the new k = 58 budget. -/
namespace MIPStar.Connes.Phase3Obstruction.Mass58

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

private theorem prefixPath : Path (tiny 9) (tiny 58) (3467*tiny 41) ((1/128)*(tiny 58)^2/(tiny 71)) 6 (959*tiny 17) (1273*tiny 59) ((6183641/5)*tiny 27) := by
  have h0 : Launch (tiny 9) (tiny 58) (3467*tiny 41) ((1/128)*(tiny 58)^2/(tiny 71)) (875*tiny 17) (6367*tiny 55) (6823*tiny 21) := by
    constructor <;> norm_num [tiny,CommonCut.w,growth]
  have h1 : Step (tiny 9) (tiny 58) (6367*tiny 55) (tiny 11) (8171*tiny 64) (199*tiny 19) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h2 : Step (tiny 9) (tiny 58) (8171*tiny 64) (tiny 15) (3273*tiny 61) (2043*tiny 27) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h3 : Step (tiny 9) (tiny 58) (3273*tiny 61) (tiny 16) (4143*tiny 59) (6547*tiny 26) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h4 : Step (tiny 9) (tiny 58) (4143*tiny 59) (tiny 16) (4661*tiny 58) (259*tiny 19) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h5 : Step (tiny 9) (tiny 58) (4661*tiny 58) (tiny 15) (309*tiny 55) (2331*tiny 22) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h6 : Step (tiny 9) (tiny 58) (309*tiny 55) (tiny 14) (1273*tiny 59) (4945*tiny 25) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have p := (((((((Path.first h0).step h1 (by norm_num [tiny,growth])).step h2 (by norm_num [tiny,growth])).step h3 (by norm_num [tiny,growth])).step h4 (by norm_num [tiny,growth])).step h5 (by norm_num [tiny,growth])).step h6 (by norm_num [tiny,growth]))
  convert p using 1 <;> norm_num [tiny]

private theorem broadPath :
    BroadClip.Path (tiny 58) (2^26) (2239*tiny 107) (row (tiny 9)) (1827*tiny 62) (((6183641/5)*tiny 27)+(5093*tiny 28)) 0 (3095*tiny 88) (309823*tiny 25) := by
  have h0 : BroadClip.Step (tiny 58) (2^26) (2239*tiny 107) ((1536/5)*tiny 0) (1827*tiny 62) ((12392747/5)*tiny 28) 0 ((3072/5)*tiny 0) (2921*tiny 80) (309819*tiny 25) (2799*tiny 77) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have h1 : BroadClip.Step (tiny 58) (2^26) (2239*tiny 107) ((3072/5)*tiny 0) (2921*tiny 80) (309819*tiny 25) (2799*tiny 77) ((6144/5)*tiny 0) (5223*tiny 89) (77455*tiny 23) (4899*tiny 76) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have h2 : BroadClip.Step (tiny 58) (2^26) (2239*tiny 107) ((6144/5)*tiny 0) (5223*tiny 89) (77455*tiny 23) (4899*tiny 76) ((12288/5)*tiny 0) (7005*tiny 93) (309821*tiny 25) (853*tiny 72) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have he : BroadClip.Last (tiny 58) (2^26) (2239*tiny 107) ((12288/5)*tiny 0) (7005*tiny 93) (309821*tiny 25) (853*tiny 72) (3095*tiny 88) (309823*tiny 25) (2753*tiny 48) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.peak,BroadClip.remaining,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have p := (BroadClip.Path.more h0 (BroadClip.Path.more h1 (BroadClip.Path.more h2 (BroadClip.Path.last he))))
  convert p using 1 <;> norm_num [tiny,row]

private theorem endPath :
    Tail (tiny 9) (tiny 58) (2^26) (959*tiny 17) (1273*tiny 59) ((6183641/5)*tiny 27) (2895*tiny 17) (3095*tiny 88) (309823*tiny 25) (tiny 13) (1827*tiny 62) (5093*tiny 28) (4371*tiny 7) (2239*tiny 107) := by
  constructor
  · constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  all_goals first | exact broadPath | norm_num [tiny,imageBound,row,growth]

theorem coverTargets : Targets (tiny 9) (tiny 58) (3467*tiny 41) ((1/128)*(tiny 58)^2/(tiny 71)) (269*tiny 18) (3095*tiny 88) (7191*tiny 90) (5*tiny 22) (2^26) := by
  refine ⟨by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],_,_,_,_,_,_,_,_,_,_,(1405/4096),prefixPath,endPath,by norm_num [tiny,missing],by norm_num [tiny],by norm_num,by norm_num [tiny],?_,by norm_num [tiny]⟩
  constructor <;> norm_num [tiny]

theorem coverSchedule :
    ATCutMass.Schedule (tiny 9) (tiny 58) (3467*tiny 41) (tiny 71) ((1/128)*(tiny 58)^2/(tiny 71)) := by
  constructor
  · constructor <;> norm_num [tiny,Wide.lam,CommonCut.w]
  norm_num [tiny,Wide.lam]

theorem cover {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d)
    {x : ℝ} (g : Heat.Paired U x) (hb : x ≤ tiny 58) :
    ∃ n m, Nonempty (Stacked U (269*tiny 18) (3095*tiny 88) (5*tiny 22/256) (FullCap.price d m (7191*tiny 90)) n m) :=
  conditioned U g hb (fun f k => ATCutMass.quality f k (by norm_num [tiny]) (by norm_num [tiny] : (1/2:ℝ)^86 ≤ (tiny 71)) (by norm_num [tiny] : (tiny 71) ≤ (1/2:ℝ)^70)) coverSchedule coverTargets

end MIPStar.Connes.Phase3Obstruction.Mass58
