import Deprecated.Connes.ATCutMassFit.Smoother

/-!
# Four-unitary smoothing at the tighter tolerance

The reduced interface includes the six-unitary application. The parallel
four-unitary argument uses the same coverage and matching lemmas, with
the budget below. It supplies the rectangular estimate in Heat34.
-/

/-! The narrow prefix, broad tail and final occupied column. -/
namespace MIPStar.Connes.ATCutMassFit.Four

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

private theorem prefixPath : Path (7*tiny 16) (tiny 64) (7925*tiny 46) ((1/128)*(tiny 64)^2/(tiny 79)) 6 (619*tiny 15) (717*tiny 66) ((191020397/5)*tiny 37) := by
  have h0 : Launch (7*tiny 16) (tiny 64) (7925*tiny 46) ((1/128)*(tiny 64)^2/(tiny 79)) (275*tiny 14) (731*tiny 55) (2829*tiny 25) := by
    constructor <;> norm_num [tiny,CommonCut.w,growth]
  have h1 : Step (7*tiny 16) (tiny 64) (731*tiny 55) (tiny 9) (185*tiny 67) (5849*tiny 29) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h2 : Step (7*tiny 16) (tiny 64) (185*tiny 67) (tiny 15) (1489*tiny 68) (5921*tiny 37) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h3 : Step (7*tiny 16) (tiny 64) (1489*tiny 68) (tiny 16) (4225*tiny 67) (5957*tiny 34) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h4 : Step (7*tiny 16) (tiny 64) (4225*tiny 67) (tiny 16) (629*tiny 63) (2113*tiny 30) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h5 : Step (7*tiny 16) (tiny 64) (629*tiny 63) (tiny 15) (5491*tiny 67) (5033*tiny 31) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h6 : Step (7*tiny 16) (tiny 64) (5491*tiny 67) (tiny 14) (717*tiny 66) (1373*tiny 31) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have p := (((((((Path.first h0).step h1 (by norm_num [tiny,growth])).step h2 (by norm_num [tiny,growth])).step h3 (by norm_num [tiny,growth])).step h4 (by norm_num [tiny,growth])).step h5 (by norm_num [tiny,growth])).step h6 (by norm_num [tiny,growth]))
  convert p using 1 <;> norm_num [tiny]

private theorem broadPath :
    BroadClip.Path (tiny 64) (2^26) (2859*tiny 113) (row (7*tiny 16)) (2073*tiny 70) (((191020397/5)*tiny 37)+(5737*tiny 36)) 0 (6803*tiny 95) (298575*tiny 30) := by
  have h0 : BroadClip.Step (tiny 64) (2^26) (2859*tiny 113) ((196608/35)*tiny 0) (2073*tiny 70) ((191077767/5)*tiny 37) 0 ((393216/35)*tiny 0) (6653*tiny 89) (4665*tiny 24) (1787*tiny 82) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have h1 : BroadClip.Step (tiny 64) (2^26) (2859*tiny 113) ((393216/35)*tiny 0) (6653*tiny 89) (4665*tiny 24) (1787*tiny 82) ((786432/35)*tiny 0) (5959*tiny 97) (298561*tiny 30) (6255*tiny 82) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have he : BroadClip.Last (tiny 64) (2^26) (2859*tiny 113) ((786432/35)*tiny 0) (5959*tiny 97) (298561*tiny 30) (6255*tiny 82) (6803*tiny 95) (298575*tiny 30) (2551*tiny 53) := by
    constructor <;> norm_num [tiny,BroadClip.spill,BroadClip.peak,BroadClip.remaining,BroadClip.price,BroadClip.scale,Pulse.activeBudget]
  have p := (BroadClip.Path.more h0 (BroadClip.Path.more h1 (BroadClip.Path.last he)))
  convert p using 1 <;> norm_num [tiny,row]

private theorem endPath :
    Tail (7*tiny 16) (tiny 64) (2^26) (619*tiny 15) (717*tiny 66) ((191020397/5)*tiny 37) (689*tiny 16) (6803*tiny 95) (298575*tiny 30) (tiny 13) (2073*tiny 70) (5737*tiny 36) (1155*tiny 4) (2859*tiny 113) := by
  constructor
  · constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  all_goals first | exact broadPath | norm_num [tiny,imageBound,row,growth]

theorem coverTargets : Targets (7*tiny 16) (tiny 64) (7925*tiny 46) ((1/128)*(tiny 64)^2/(tiny 79)) (4147*tiny 27) (6803*tiny 95) (1143*tiny 94) (5*tiny 22) (2^26) := by
  refine ⟨by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],_,_,_,_,_,_,_,_,_,_,(1405/4096),prefixPath,endPath,by norm_num [tiny,missing],by norm_num [tiny],by norm_num,by norm_num [tiny],?_,by norm_num [tiny]⟩
  constructor <;> norm_num [tiny]

theorem coverSchedule :
    ATCutMass.Schedule (7*tiny 16) (tiny 64) (7925*tiny 46) (tiny 79) ((1/128)*(tiny 64)^2/(tiny 79)) := by
  constructor
  · constructor <;> norm_num [tiny,Wide.lam,CommonCut.w]
  norm_num [tiny,Wide.lam]

theorem cover {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d)
    {x : ℝ} (g : Heat.Paired U x) (hb : x ≤ tiny 64) :
    ∃ n m, Nonempty (Stacked U (4147*tiny 27) (6803*tiny 95) (5*tiny 22/256) (FullCap.price d m (1143*tiny 94)) n m) :=
  conditioned U g hb (fun f k => ATCutMass.quality f k (by norm_num [tiny]) (by norm_num [tiny] : (1/2:ℝ)^86 ≤ (tiny 79)) (by norm_num [tiny] : (tiny 79) ≤ (1/2:ℝ)^70)) coverSchedule coverTargets

end MIPStar.Connes.ATCutMassFit.Four

/-! A concrete budget for the full return comparison. -/

namespace MIPStar.Connes.ATCutMassFit.Four
open Terminal Crown
open SignWalk (backSq)
open ATCutTwirl (Budget)
open ShortWalk (moment)
open SignWalk (edit frame single)
noncomputable section

def tuned : Profile := ⟨256,(5029*tiny 34),0,(2371*tiny 22),(1353*tiny 30),(551*tiny 14),(4493*tiny 17),(6041*tiny 30)⟩

/-- Auxiliary costs disappear after transfer. -/
def test : Profile := ⟨256,0,0,0,0,tiny 20,tuned.distance,tuned.energy⟩

def window : Window := ⟨21,120,(7467*tiny 45),(191*tiny 48),0,0,0,(2123*tiny 33)⟩

def scheme : Plan := ⟨tuned,window,(4147*tiny 27),(6803*tiny 95),(1143*tiny 94),(3741*tiny 52),(tiny 64),(3733*tiny 52),((1/4147)*tiny 37)⟩

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1000000

def radius : ℝ := (4109*tiny 15)

theorem legitimate : ATCutPad.Admissible tuned := by
  constructor <;> norm_num [tuned,Profile.rounding,tiny]

theorem good : Budget 11 test radius (49/100) := by
  constructor
  · constructor <;> norm_num [test,tuned,Profile.rounding,tiny]
  all_goals norm_num [test,tuned,radius,backSq,moment,single,edit,frame,Profile.price,Profile.nested,tiny]

def allowance : ℝ := (159*tiny 29)

theorem valid : RaceMatch.Data scheme (5*tiny 22/256) := by
  constructor
  · constructor <;> norm_num [scheme,window,Window.gap,tiny]
  all_goals norm_num [scheme,tuned,window,Window.steps_cast,RatioMatch.budget,
    CapPrice.unitCost,CapPrice.limit,Window.rho,tiny]

theorem column : HighClip.Fits tuned (9*scheme.γ) scheme.e allowance := by
  constructor <;> norm_num [scheme,tuned,allowance,LiftCut.charge,Profile.rounding,tiny]

end
end MIPStar.Connes.ATCutMassFit.Four

namespace MIPStar.Connes.ATCutMassFit
open Terminal Crown

theorem providesFour : ATCutPad.Provides Four.test 64 := by
  intro d h _ _ U g
  obtain ⟨n,m,⟨C⟩⟩ := Four.cover U g le_rfl
  obtain ⟨A,hA⟩ := ATCutPad.from_stacked Four.valid Four.column Four.legitimate C g.ready le_rfl
  exact ⟨A,ATCutPad.relabel hA rfl rfl rfl⟩

theorem pairedFour {d : ℕ} [NeZero d] {δ β : ℝ} {B : Crown.Base d} (g : B.Inputs δ)
    (q : Heat.Paired B.H (tiny 64)) (s : Heat.Paired B.G (tiny 64))
    (h : Thermal.Ready (ATCutPad.Four.padded B).H β)
    (k : Thermal.Ready (ATCutPad.Four.padded B).G β)
    (hd : 128*δ ≤ β) (hb : β ≤ tiny 64) (hz : δ ≤ tiny 15) : Crown.Near (1/2) B.g B.l :=
  ATCutTwirl.four providesFour Four.good g q s h k hd
    (hb.trans (by norm_num [tiny,ShortWalk.power,Four.test,Four.tuned])) hz

open Weighted AltPort
variable {δ β : ℝ}

theorem smoothFour (s : BasePair δ β) (hd : 128*δ ≤ β)
    (hb : β ≤ tiny 64) (hz : δ ≤ tiny 15) : Rigidity δ := by
  intro d _ B g
  obtain ⟨q,r⟩ := s g
  obtain ⟨h,k⟩ := s (ATCutPad.Four.inputs g)
  exact pairedFour g (loosen q hb) (loosen r hb) h.ready k.ready hd hb hz

#print axioms smoothFour
end MIPStar.Connes.ATCutMassFit
