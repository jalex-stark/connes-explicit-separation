import Connes.Phase3Obstruction.Mass65Cover

/-! Generated from ATCutMassFit/render.py using the new k = 65 budget. -/
namespace MIPStar.Connes.Phase3Obstruction.Mass65
open Terminal Crown
noncomputable section

def tuned : Profile := ⟨256,(4777*tiny 34),0,(2995*tiny 23),(2571*tiny 31),(3503*tiny 17),(7167*tiny 18),(1435*tiny 28)⟩

/-- Auxiliary costs disappear after transfer. -/
def test : Profile := ⟨256,0,0,0,0,tiny 20,tuned.distance,tuned.energy⟩

def window : Window := ⟨21,120,(3621*tiny 44),(2903*tiny 52),0,0,0,(8067*tiny 35)⟩

def scheme : Plan := ⟨tuned,window,(163*tiny 23),(25*tiny 87),(1805*tiny 95),(3627*tiny 52),(tiny 65),(7241*tiny 53),((1/163)*tiny 42)⟩

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1000000

theorem legitimate : ATCutPad.Admissible tuned := by
  constructor <;> norm_num [tuned,Profile.rounding,tiny]

def allowance : ℝ := (2417*tiny 33)

theorem valid : RaceMatch.Data scheme (5*tiny 22/256) := by
  constructor
  · constructor <;> norm_num [scheme,window,Window.gap,tiny]
  all_goals norm_num [scheme,tuned,window,Window.steps_cast,RatioMatch.budget,
    CapPrice.unitCost,CapPrice.limit,Window.rho,tiny]

theorem column : HighClip.Fits tuned (9*scheme.γ) scheme.e allowance := by
  constructor <;> norm_num [scheme,tuned,allowance,LiftCut.charge,Profile.rounding,tiny]

theorem provide : ATCutPad.Provides test 65 := by
  intro d h _ _ U g
  obtain ⟨n,m,⟨C⟩⟩ := cover U g le_rfl
  obtain ⟨A,hA⟩ := ATCutPad.from_stacked valid column legitimate C g.ready le_rfl
  exact ⟨A,ATCutPad.relabel hA rfl rfl rfl⟩

#print axioms provide
end
end MIPStar.Connes.Phase3Obstruction.Mass65
