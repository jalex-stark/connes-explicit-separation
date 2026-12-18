module

public import Connes.HingeGames
public import Connes.FluxFit.Final

@[expose] public section
/-! HINGE §8. Substitute the trace and compression estimates for the
two matching steps, retaining the heat and rectangular improvements. -/
namespace MIPStar.Connes.Hinge.Flux
open Crown ThomGame.Analysis FluxFit

theorem denial : Heat.Denial 115 := by
  intro d hd B g
  exact Heat.deny providesSix Six.good (by decide) (by norm_num [tiny,ShortWalk.power,Six.tuned]) g

theorem no : ¬ Witness (tiny 206) := exclude (by decide) (by decide) denial

#print axioms denial
#print axioms no
end MIPStar.Connes.Hinge.Flux
