import Deprecated.Connes.Phase3Obstruction.Mass67Cover

/-! Generated from ATCutMassFit/render.py using the new k = 67 budget. -/
namespace MIPStar.Connes.Phase3Obstruction.Mass67
open Terminal Crown
noncomputable section

def tuned : Profile := ⟨256,(6105*tiny 36),0,(2693*tiny 24),(3285*tiny 33),(4697*tiny 18),(4749*tiny 18),(3667*tiny 31)⟩

/-- Auxiliary costs disappear after transfer. -/
def test : Profile := ⟨256,0,0,0,0,tiny 20,tuned.distance,tuned.energy⟩

def window : Window := ⟨21,120,(4579*tiny 46),(1855*tiny 53),0,0,0,(5155*tiny 36)⟩

def scheme : Plan := ⟨tuned,window,(4707*tiny 29),(5115*tiny 98),(3143*tiny 99),(287*tiny 50),(tiny 67),(2289*tiny 53),((1/4707)*tiny 38)⟩

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1000000

theorem legitimate : ATCutPad.Admissible tuned := by
  constructor <;> norm_num [tuned,Profile.rounding,tiny]

def allowance : ℝ := (6177*tiny 36)

theorem valid : RaceMatch.Data scheme (5*tiny 22/256) := by
  constructor
  · constructor <;> norm_num [scheme,window,Window.gap,tiny]
  all_goals norm_num [scheme,tuned,window,Window.steps_cast,RatioMatch.budget,
    CapPrice.unitCost,CapPrice.limit,Window.rho,tiny]

theorem column : HighClip.Fits tuned (9*scheme.γ) scheme.e allowance := by
  constructor <;> norm_num [scheme,tuned,allowance,LiftCut.charge,Profile.rounding,tiny]

theorem provide : ATCutPad.Provides test 67 := by
  intro d h _ _ U g
  obtain ⟨n,m,⟨C⟩⟩ := cover U g le_rfl
  obtain ⟨A,hA⟩ := ATCutPad.from_stacked valid column legitimate C g.ready le_rfl
  exact ⟨A,ATCutPad.relabel hA rfl rfl rfl⟩

#print axioms provide
end
end MIPStar.Connes.Phase3Obstruction.Mass67
