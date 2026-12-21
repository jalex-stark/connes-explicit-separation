import Connes.HeatTightChannels
import Connes.ResidueGap
import Connes.ATCutTwirl.Main
import Connes.ATCutPad.Matching

/-! A concrete budget for the full return comparison. -/

namespace MIPStar.Connes.ATCutMassFit.Six
open Terminal Crown
open SignWalk (backSq)
open ATCutTwirl (Budget)
open ShortWalk (moment)
open SignWalk (edit frame single)
noncomputable section

def tuned : Profile := ⟨256,(1129*tiny 30),0,(4959*tiny 20),(2429*tiny 29),(3187*tiny 15),(3263*tiny 15),(5423*tiny 28)⟩

/-- Auxiliary costs disappear after transfer. -/
def test : Profile := ⟨256,0,0,0,0,tiny 20,tuned.distance,tuned.energy⟩

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1000000

def radius : ℝ := (6237*tiny 14)

theorem good : Budget 10 test radius (7/5) := by
  constructor
  · constructor <;> norm_num [test,tuned,Profile.rounding,tiny]
  all_goals norm_num [test,tuned,radius,backSq,moment,single,edit,frame,Profile.price,Profile.nested,tiny]

end
end MIPStar.Connes.ATCutMassFit.Six
