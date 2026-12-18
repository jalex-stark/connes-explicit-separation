module

public import Connes.ResidueGap
public import Connes.ThermalPotential
public import Connes.SignWalk.Main
public import Connes.RaceMatch.Final

@[expose] public section
/-! A concrete budget for the full return comparison. -/

namespace MIPStar.Connes.FluxFit.Six
open Terminal Crown
open SignWalk (Budget backSq)
open ShortWalk (moment)
open SignWalk (edit frame single)
noncomputable section

def tuned : Profile := ⟨256,(481*tiny 31),0,(7973*tiny 21),(1035*tiny 30),(5715*tiny 16),(1437*tiny 14),(tiny 17)⟩

def window : Window := ⟨21,120,(87*tiny 39),(4677*tiny 53),0,0,0,(6497*tiny 35)⟩

def scheme : Plan := ⟨tuned,window,(7025*tiny 25),(3783*tiny 95),(6211*tiny 97),(5569*tiny 53),(tiny 65),(5567*tiny 53),((1/7025)*tiny 40)⟩

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1000000

def radius : ℝ := (4771*tiny 14)

theorem good : Budget 12 tuned radius (7/5) := by
  constructor
  · constructor <;> norm_num [tuned,Profile.rounding,tiny]
  all_goals norm_num [tuned,radius,backSq,moment,single,edit,frame,Profile.price,Profile.nested,tiny]

def allowance : ℝ := (7783*tiny 35)

theorem valid : RaceMatch.Data scheme (5*tiny 22/256) := by
  constructor
  · constructor <;> norm_num [scheme,window,Window.gap,tiny]
  all_goals norm_num [scheme,tuned,window,Window.steps_cast,RatioMatch.budget,
    CapPrice.unitCost,CapPrice.limit,Window.rho,tiny]

theorem column : HighClip.Fits tuned (9*scheme.γ) scheme.e allowance := by
  constructor <;> norm_num [scheme,tuned,allowance,LiftCut.charge,Profile.rounding,tiny]

end
end MIPStar.Connes.FluxFit.Six
