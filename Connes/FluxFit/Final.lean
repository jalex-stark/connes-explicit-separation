import Connes.SchurCut.Assemble
import Connes.JointTest.Allowance
import Connes.ResidueGap
import Connes.ThermalPotential
import Connes.SignWalk.Main
import Connes.RaceMatch.Final
import Connes.FluxFit.SixCover
import Connes.FluxFit.SixBudget

/-! The two marked applications with their separate numerical budgets. -/
namespace MIPStar.Connes.FluxFit
open Terminal Crown

theorem providesSix : Provides Six.tuned 65 := by
  intro d h _ _ U g
  obtain ⟨n,m,⟨C⟩⟩ := Six.cover U g le_rfl
  exact RaceMatch.from_stacked Six.valid Six.column Six.good.toAdmissible C g.ready le_rfl

end MIPStar.Connes.FluxFit
