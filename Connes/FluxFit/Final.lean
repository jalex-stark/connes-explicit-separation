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

theorem pairedSix {d : ℕ} [NeZero d] {δ η β : ℝ} {B : Weighted.Six d} (g : B.Inputs δ η)
    (q : Thermal.Paired B.H (tiny 65)) (s : Thermal.Paired B.G (tiny 65))
    (h : Thermal.Ready (Relax.Independent.padded B).H β)
    (k : Thermal.Ready (Relax.Independent.padded B).G β)
    (hd : 128*δ ≤ β) (hb : β ≤ tiny 65) (hz : η ≤ tiny 15) : False :=
  SignWalk.impossible providesSix Six.good g q s h k hd
    (hb.trans (by norm_num [tiny,ShortWalk.power,Six.tuned])) hz

end MIPStar.Connes.FluxFit
