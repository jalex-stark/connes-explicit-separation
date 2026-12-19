import Connes.Phase3Obstruction.Mass62Cover

/-! Generated from ATCutMassFit/render.py using the new k = 62 budget. -/
namespace MIPStar.Connes.Phase3Obstruction.Mass62
open Terminal Crown
noncomputable section

def tuned : Profile := ⟨256,(7*tiny 23),0,(3039*tiny 21),(3857*tiny 30),(7057*tiny 17),(7299*tiny 17),(4305*tiny 28)⟩

/-- Auxiliary costs disappear after transfer. -/
def test : Profile := ⟨256,0,0,0,0,tiny 20,tuned.distance,tuned.energy⟩

def window : Window := ⟨21,120,(2691*tiny 42),(1089*tiny 49),0,0,0,(1513*tiny 31)⟩

def scheme : Plan := ⟨tuned,window,(2655*tiny 25),(7067*tiny 92),(4353*tiny 93),(1347*tiny 49),(tiny 62),(5381*tiny 51),((1/2655)*tiny 37)⟩

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1000000

theorem legitimate : ATCutPad.Admissible tuned := by
  constructor <;> norm_num [tuned,Profile.rounding,tiny]

def allowance : ℝ := (7253*tiny 33)

theorem valid : RaceMatch.Data scheme (5*tiny 22/256) := by
  constructor
  · constructor <;> norm_num [scheme,window,Window.gap,tiny]
  all_goals norm_num [scheme,tuned,window,Window.steps_cast,RatioMatch.budget,
    CapPrice.unitCost,CapPrice.limit,Window.rho,tiny]

theorem column : HighClip.Fits tuned (9*scheme.γ) scheme.e allowance := by
  constructor <;> norm_num [scheme,tuned,allowance,LiftCut.charge,Profile.rounding,tiny]

theorem provide : ATCutPad.Provides test 62 := by
  intro d h _ _ U g
  obtain ⟨n,m,⟨C⟩⟩ := cover U g le_rfl
  obtain ⟨A,hA⟩ := ATCutPad.from_stacked valid column legitimate C g.ready le_rfl
  exact ⟨A,ATCutPad.relabel hA rfl rfl rfl⟩

#print axioms provide
end
end MIPStar.Connes.Phase3Obstruction.Mass62
