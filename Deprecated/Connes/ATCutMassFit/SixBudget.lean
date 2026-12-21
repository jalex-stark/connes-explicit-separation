import Connes.ATCutMassFit.SixBudget
import Deprecated.Connes.ATCutTwirl.Main
import Deprecated.Connes.ShortBand.Global
import Deprecated.Connes.CapPrice.Pooled
import Deprecated.Connes.RaceMatch.Mixing
import Deprecated.Connes.HeatMove
import Deprecated.Connes.JointTest.Seed
import Deprecated.Connes.FreshGap.Retrieval

/-! Declarations formerly in `Connes.ATCutMassFit.SixBudget` that no main theorem uses. -/

/-! A concrete budget for the full return comparison. -/

namespace MIPStar.Connes.ATCutMassFit.Six
open Terminal Crown
open SignWalk (backSq)
open ATCutTwirl (Budget)
open ShortWalk (moment)
open SignWalk (edit frame single)
noncomputable section

def window : Window := ⟨21,120,(405*tiny 39),(5489*tiny 51),0,0,0,(7625*tiny 33)⟩

def scheme : Plan := ⟨tuned,window,(4357*tiny 24),(5123*tiny 91),(2217*tiny 91),(6487*tiny 51),(tiny 60),(6479*tiny 51),((1/4357)*tiny 36)⟩

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1000000

theorem legitimate : ATCutPad.Admissible tuned := by
  constructor <;> norm_num [tuned,Profile.rounding,tiny]

def allowance : ℝ := (4567*tiny 32)

theorem valid : RaceMatch.Data scheme (5*tiny 22/256) := by
  constructor
  · constructor <;> norm_num [scheme,window,Window.gap,tiny]
  all_goals norm_num [scheme,tuned,window,Window.steps_cast,RatioMatch.budget,
    CapPrice.unitCost,CapPrice.limit,Window.rho,tiny]

theorem column : HighClip.Fits tuned (9*scheme.γ) scheme.e allowance := by
  constructor <;> norm_num [scheme,tuned,allowance,LiftCut.charge,Profile.rounding,tiny]

end
end MIPStar.Connes.ATCutMassFit.Six
