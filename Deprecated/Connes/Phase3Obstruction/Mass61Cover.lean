import Deprecated.Connes.ATCutMassFit.Smoother

/-! Generated from ATCutMassFit/render.py using the new k = 61 budget. -/
namespace MIPStar.Connes.Phase3Obstruction.Mass61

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

private theorem prefixPath : Path (105*tiny 17) (tiny 61) (4227*tiny 43) ((1/128)*(tiny 61)^2/(tiny 74)) 6 (821*tiny 16) (8065*tiny 67) ((4164719/5)*tiny 29) := by
  have h0 : Launch (105*tiny 17) (tiny 61) (4227*tiny 43) ((1/128)*(tiny 61)^2/(tiny 74)) (775*tiny 16) (4405*tiny 57) (5499*tiny 24) := by
    constructor <;> norm_num [tiny,CommonCut.w,growth]
  have h1 : Step (105*tiny 17) (tiny 61) (4405*tiny 57) (tiny 11) (5307*tiny 67) (2203*tiny 25) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h2 : Step (105*tiny 17) (tiny 61) (5307*tiny 67) (tiny 14) (4119*tiny 67) (1327*tiny 31) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h3 : Step (105*tiny 17) (tiny 61) (4119*tiny 67) (tiny 15) (5131*tiny 66) (515*tiny 29) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h4 : Step (105*tiny 17) (tiny 61) (5131*tiny 66) (tiny 15) (8099*tiny 66) (1283*tiny 29) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h5 : Step (105*tiny 17) (tiny 61) (8099*tiny 66) (tiny 15) (159*tiny 60) (2025*tiny 29) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h6 : Step (105*tiny 17) (tiny 61) (159*tiny 60) (tiny 14) (8065*tiny 67) (5089*tiny 31) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have p := (((((((Path.first h0).step h1 (by norm_num [tiny,growth])).step h2 (by norm_num [tiny,growth])).step h3 (by norm_num [tiny,growth])).step h4 (by norm_num [tiny,growth])).step h5 (by norm_num [tiny,growth])).step h6 (by norm_num [tiny,growth]))
  convert p using 1 <;> norm_num [tiny]

private theorem broadPath :
    BroadClip.Path (tiny 61) (2^26) (4691*tiny 112) (row (105*tiny 17)) (1795*tiny 67) (((4164719/5)*tiny 29)+(4033*tiny 33)) 0 (6213*tiny 93) (208303*tiny 27) := by
  have h0 : BroadClip.Step (tiny 61) (2^26) (4691*tiny 112) ((131072/175)*tiny 0) (1795*tiny 67) ((66655669/5)*tiny 33) 0 ((262144/175)*tiny 0) (3197*tiny 85) (208299*tiny 27) (733*tiny 79) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have h1 : BroadClip.Step (tiny 61) (2^26) (4691*tiny 112) ((262144/175)*tiny 0) (3197*tiny 85) (208299*tiny 27) (733*tiny 79) ((524288/175)*tiny 0) (6033*tiny 94) (416599*tiny 28) (5131*tiny 80) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have h2 : BroadClip.Step (tiny 61) (2^26) (4691*tiny 112) ((524288/175)*tiny 0) (6033*tiny 94) (416599*tiny 28) (5131*tiny 80) ((1048576/175)*tiny 0) (4157*tiny 97) (52075*tiny 25) (7147*tiny 79) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have he : BroadClip.Last (tiny 61) (2^26) (4691*tiny 112) ((1048576/175)*tiny 0) (4157*tiny 97) (52075*tiny 25) (7147*tiny 79) (6213*tiny 93) (208303*tiny 27) (7217*tiny 52) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.peak,BroadClip.remaining,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have p := (BroadClip.Path.more h0 (BroadClip.Path.more h1 (BroadClip.Path.more h2 (BroadClip.Path.last he))))
  convert p using 1 <;> norm_num [tiny,row]

private theorem endPath :
    Tail (105*tiny 17) (tiny 61) (2^26) (821*tiny 16) (8065*tiny 67) ((4164719/5)*tiny 29) (553*tiny 15) (6213*tiny 93) (208303*tiny 27) (tiny 13) (1795*tiny 67) (4033*tiny 33) (2865*tiny 6) (4691*tiny 112) := by
  constructor
  · constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  all_goals first | exact broadPath | norm_num [tiny,imageBound,row,growth]

theorem coverTargets : Targets (105*tiny 17) (tiny 61) (4227*tiny 43) ((1/128)*(tiny 61)^2/(tiny 74)) (5787*tiny 25) (6213*tiny 93) (1401*tiny 92) (5*tiny 22) (2^26) := by
  refine ⟨by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],_,_,_,_,_,_,_,_,_,_,(1405/4096),prefixPath,endPath,by norm_num [tiny,missing],by norm_num [tiny],by norm_num,by norm_num [tiny],?_,by norm_num [tiny]⟩
  constructor <;> norm_num [tiny]

theorem coverSchedule :
    ATCutMass.Schedule (105*tiny 17) (tiny 61) (4227*tiny 43) (tiny 74) ((1/128)*(tiny 61)^2/(tiny 74)) := by
  constructor
  · constructor <;> norm_num [tiny,Wide.lam,CommonCut.w]
  norm_num [tiny,Wide.lam]

theorem cover {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d)
    {x : ℝ} (g : Heat.Paired U x) (hb : x ≤ tiny 61) :
    ∃ n m, Nonempty (Stacked U (5787*tiny 25) (6213*tiny 93) (5*tiny 22/256) (FullCap.price d m (1401*tiny 92)) n m) :=
  conditioned U g hb (fun f k => ATCutMass.quality f k (by norm_num [tiny]) (by norm_num [tiny] : (1/2:ℝ)^86 ≤ (tiny 74)) (by norm_num [tiny] : (tiny 74) ≤ (1/2:ℝ)^70)) coverSchedule coverTargets

end MIPStar.Connes.Phase3Obstruction.Mass61
