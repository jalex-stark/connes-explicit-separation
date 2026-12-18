module

public import Connes.HeatTightChannels
public import Connes.ResidueGap
public import Connes.ATCutTwirl.Main
public import Connes.ATCutPad.Matching

@[expose] public section
/-! A concrete budget for the full return comparison. -/

namespace MIPStar.Connes.ATCutSwing.Six
open Terminal Crown
open SignWalk (backSq)
open ATCutTwirl (Budget)
open ShortWalk (moment)
open SignWalk (edit frame single)
noncomputable section

def tuned : Profile := ⟨256,(3633*tiny 32),0,(7353*tiny 21),(7817*tiny 31),(343*tiny 12),(5611*tiny 16),(4363*tiny 28)⟩

/-- Auxiliary costs disappear after transfer. -/
def test : Profile := ⟨256,0,0,0,0,tiny 20,tuned.distance,tuned.energy⟩

def window : Window := ⟨21,120,(659*tiny 40),(69*tiny 45),0,0,0,(6135*tiny 33)⟩

def scheme : Plan := ⟨tuned,window,(6459*tiny 25),(3391*tiny 91),(5439*tiny 93),(5277*tiny 51),(tiny 61),(5271*tiny 51),((1/6459)*tiny 36)⟩

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1000000

def radius : ℝ := (1321*tiny 12)

theorem legitimate : ATCutPad.Admissible tuned := by
  constructor <;> norm_num [tuned,Profile.rounding,tiny]

theorem good : Budget 10 test radius (7/5) := by
  constructor
  · constructor <;> norm_num [test,tuned,Profile.rounding,tiny]
  all_goals norm_num [test,tuned,radius,backSq,moment,single,edit,frame,Profile.price,Profile.nested,tiny]

def allowance : ℝ := (7349*tiny 33)

theorem valid : RaceMatch.Data scheme (5*tiny 22/256) := by
  constructor
  · constructor <;> norm_num [scheme,window,Window.gap,tiny]
  all_goals norm_num [scheme,tuned,window,Window.steps_cast,RatioMatch.budget,
    CapPrice.unitCost,CapPrice.limit,Window.rho,tiny]

theorem column : HighClip.Fits tuned (9*scheme.γ) scheme.e allowance := by
  constructor <;> norm_num [scheme,tuned,allowance,LiftCut.charge,Profile.rounding,tiny]

end
end MIPStar.Connes.ATCutSwing.Six
