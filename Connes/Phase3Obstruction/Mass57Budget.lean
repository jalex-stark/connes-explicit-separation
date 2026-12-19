import Connes.Phase3Obstruction.Mass57Cover

/-! Generated from ATCutMassFit/render.py using the new k = 57 budget. -/
namespace MIPStar.Connes.Phase3Obstruction.Mass57
open Terminal Crown
noncomputable section

def tuned : Profile := ⟨256,(6511*tiny 30),0,(4313*tiny 17),(1751*tiny 26),(1051*tiny 12),(4423*tiny 14),(3909*tiny 25)⟩

/-- Auxiliary costs disappear after transfer. -/
def test : Profile := ⟨256,0,0,0,0,tiny 20,tuned.distance,tuned.energy⟩

def window : Window := ⟨21,120,(4657*tiny 40),(3957*tiny 48),0,0,0,(5497*tiny 30)⟩

def scheme : Plan := ⟨tuned,window,(237*tiny 17),(1323*tiny 84),(2347*tiny 86),(2329*tiny 47),(tiny 57),(291*tiny 44),((1/237)*tiny 40)⟩

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1000000

theorem legitimate : ATCutPad.Admissible tuned := by
  constructor <;> norm_num [tuned,Profile.rounding,tiny]

def allowance : ℝ := (823*tiny 27)

theorem valid : RaceMatch.Data scheme (5*tiny 22/256) := by
  constructor
  · constructor <;> norm_num [scheme,window,Window.gap,tiny]
  all_goals norm_num [scheme,tuned,window,Window.steps_cast,RatioMatch.budget,
    CapPrice.unitCost,CapPrice.limit,Window.rho,tiny]

theorem column : HighClip.Fits tuned (9*scheme.γ) scheme.e allowance := by
  constructor <;> norm_num [scheme,tuned,allowance,LiftCut.charge,Profile.rounding,tiny]

theorem provide : ATCutPad.Provides test 57 := by
  intro d h _ _ U g
  obtain ⟨n,m,⟨C⟩⟩ := cover U g le_rfl
  obtain ⟨A,hA⟩ := ATCutPad.from_stacked valid column legitimate C g.ready le_rfl
  exact ⟨A,ATCutPad.relabel hA rfl rfl rfl⟩

#print axioms provide
end
end MIPStar.Connes.Phase3Obstruction.Mass57
