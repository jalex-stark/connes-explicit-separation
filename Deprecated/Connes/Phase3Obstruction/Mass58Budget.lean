import Deprecated.Connes.Phase3Obstruction.Mass58Cover

/-! Generated from ATCutMassFit/render.py using the new k = 58 budget. -/
namespace MIPStar.Connes.Phase3Obstruction.Mass58
open Terminal Crown
noncomputable section

def tuned : Profile := ⟨256,(2605*tiny 30),0,(4891*tiny 18),(5603*tiny 29),(3165*tiny 14),(3253*tiny 14),(6255*tiny 27)⟩

/-- Auxiliary costs disappear after transfer. -/
def test : Profile := ⟨256,0,0,0,0,tiny 20,tuned.distance,tuned.energy⟩

def window : Window := ⟨21,120,(3561*tiny 41),(3167*tiny 49),0,0,0,(4399*tiny 31)⟩

def scheme : Plan := ⟨tuned,window,(269*tiny 18),(3095*tiny 88),(7191*tiny 90),(7125*tiny 50),(tiny 58),(7121*tiny 50),((1/269)*tiny 40)⟩

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1000000

theorem legitimate : ATCutPad.Admissible tuned := by
  constructor <;> norm_num [tuned,Profile.rounding,tiny]

def allowance : ℝ := (2633*tiny 30)

theorem valid : RaceMatch.Data scheme (5*tiny 22/256) := by
  constructor
  · constructor <;> norm_num [scheme,window,Window.gap,tiny]
  all_goals norm_num [scheme,tuned,window,Window.steps_cast,RatioMatch.budget,
    CapPrice.unitCost,CapPrice.limit,Window.rho,tiny]

theorem column : HighClip.Fits tuned (9*scheme.γ) scheme.e allowance := by
  constructor <;> norm_num [scheme,tuned,allowance,LiftCut.charge,Profile.rounding,tiny]

theorem provide : ATCutPad.Provides test 58 := by
  intro d h _ _ U g
  obtain ⟨n,m,⟨C⟩⟩ := cover U g le_rfl
  obtain ⟨A,hA⟩ := ATCutPad.from_stacked valid column legitimate C g.ready le_rfl
  exact ⟨A,ATCutPad.relabel hA rfl rfl rfl⟩

#print axioms provide
end
end MIPStar.Connes.Phase3Obstruction.Mass58
