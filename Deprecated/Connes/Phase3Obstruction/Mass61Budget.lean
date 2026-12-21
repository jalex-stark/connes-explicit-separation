import Deprecated.Connes.Phase3Obstruction.Mass61Cover

/-! Generated from ATCutMassFit/render.py using the new k = 61 budget. -/
namespace MIPStar.Connes.Phase3Obstruction.Mass61
open Terminal Crown
noncomputable section

def tuned : Profile := ⟨256,(2503*tiny 32),0,(3291*tiny 20),(5385*tiny 31),(5193*tiny 16),(2639*tiny 15),(6011*tiny 29)⟩

/-- Auxiliary costs disappear after transfer. -/
def test : Profile := ⟨256,0,0,0,0,tiny 20,tuned.distance,tuned.energy⟩

def window : Window := ⟨21,120,(223*tiny 39),(6085*tiny 52),0,0,0,(4227*tiny 33)⟩

def scheme : Plan := ⟨tuned,window,(5787*tiny 25),(6213*tiny 93),(1401*tiny 92),(7147*tiny 52),(tiny 61),(7135*tiny 52),((1/5787)*tiny 36)⟩

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1000000

theorem legitimate : ATCutPad.Admissible tuned := by
  constructor <;> norm_num [tuned,Profile.rounding,tiny]

def allowance : ℝ := (2531*tiny 32)

theorem valid : RaceMatch.Data scheme (5*tiny 22/256) := by
  constructor
  · constructor <;> norm_num [scheme,window,Window.gap,tiny]
  all_goals norm_num [scheme,tuned,window,Window.steps_cast,RatioMatch.budget,
    CapPrice.unitCost,CapPrice.limit,Window.rho,tiny]

theorem column : HighClip.Fits tuned (9*scheme.γ) scheme.e allowance := by
  constructor <;> norm_num [scheme,tuned,allowance,LiftCut.charge,Profile.rounding,tiny]

theorem provide : ATCutPad.Provides test 61 := by
  intro d h _ _ U g
  obtain ⟨n,m,⟨C⟩⟩ := cover U g le_rfl
  obtain ⟨A,hA⟩ := ATCutPad.from_stacked valid column legitimate C g.ready le_rfl
  exact ⟨A,ATCutPad.relabel hA rfl rfl rfl⟩

#print axioms provide
end
end MIPStar.Connes.Phase3Obstruction.Mass61
