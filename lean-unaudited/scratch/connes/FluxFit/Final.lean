import scratch.connes.FluxFit.FourCover
import scratch.connes.FluxFit.FourBudget
import scratch.connes.FluxFit.SixCover
import scratch.connes.FluxFit.SixBudget
import scratch.connes.RaceMatch.Final
import scratch.connes.SignWalk.Result

/-! The two marked applications with their separate numerical budgets. -/
namespace MIPStar.Connes.FluxFit
open Terminal Crown

theorem providesFour : Provides Four.tuned 68 := by
  intro d h _ _ U g
  obtain ⟨n,m,⟨C⟩⟩ := Four.cover U g le_rfl
  exact RaceMatch.from_stacked Four.valid Four.column Four.good.toAdmissible C g.ready le_rfl

theorem providesSix : Provides Six.tuned 65 := by
  intro d h _ _ U g
  obtain ⟨n,m,⟨C⟩⟩ := Six.cover U g le_rfl
  exact RaceMatch.from_stacked Six.valid Six.column Six.good.toAdmissible C g.ready le_rfl

theorem pairedFour {d : ℕ} [NeZero d] {δ β : ℝ} {B : Crown.Base d} (g : B.Inputs δ)
    (q : Thermal.Paired B.H (tiny 68)) (s : Thermal.Paired B.G (tiny 68))
    (h : Thermal.Ready (Relax.Four.padded B).H β)
    (k : Thermal.Ready (Relax.Four.padded B).G β)
    (hd : 128*δ ≤ β) (hb : β ≤ tiny 68) (hz : δ ≤ tiny 15) : Crown.Near (1/2) B.g B.l :=
  SignWalk.four providesFour Four.good g q s h k hd
    (hb.trans (by norm_num [tiny,ShortWalk.power,Four.tuned])) hz

theorem pairedSix {d : ℕ} [NeZero d] {δ η β : ℝ} {B : Weighted.Six d} (g : B.Inputs δ η)
    (q : Thermal.Paired B.H (tiny 65)) (s : Thermal.Paired B.G (tiny 65))
    (h : Thermal.Ready (Relax.Independent.padded B).H β)
    (k : Thermal.Ready (Relax.Independent.padded B).G β)
    (hd : 128*δ ≤ β) (hb : β ≤ tiny 65) (hz : η ≤ tiny 15) : False :=
  SignWalk.impossible providesSix Six.good g q s h k hd
    (hb.trans (by norm_num [tiny,ShortWalk.power,Six.tuned])) hz

theorem rigid_fluxfit : Rigidity (tiny 131) :=
  SignWalk.rigid providesFour Four.good (by decide) (by norm_num [tiny,ShortWalk.power,Four.tuned])

theorem refute_fluxfit {d : ℕ} [NeZero d] {B : Weighted.Six d}
    (g : B.Inputs (tiny 128) (tiny 15)) : False :=
  SignWalk.refute providesSix Six.good (by decide) (by norm_num [tiny,ShortWalk.power,Six.tuned]) g

theorem no_fluxfit : ¬ Witness (tiny 232) :=
  SignWalk.exclude providesSix Six.good (by decide) (by decide) (by norm_num [tiny,ShortWalk.power,Six.tuned])

end MIPStar.Connes.FluxFit
