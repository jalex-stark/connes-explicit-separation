module

public import Connes.ATCutMassFit.SixCover
public import Connes.ATCutMassFit.SixBudget

@[expose] public section
/-! The two marked applications with their separate numerical budgets. -/
namespace MIPStar.Connes.ATCutMassFit
open Terminal Crown

theorem providesSix : ATCutPad.Provides Six.test 60 := by
  intro d h _ _ U g
  obtain ⟨n,m,⟨C⟩⟩ := Six.cover U g le_rfl
  obtain ⟨A,hA⟩ := ATCutPad.from_stacked Six.valid Six.column Six.legitimate C g.ready le_rfl
  exact ⟨A,ATCutPad.relabel hA rfl rfl rfl⟩

theorem pairedSix {d : ℕ} [NeZero d] {δ η β : ℝ} {B : Weighted.Six d} (g : B.Inputs δ η)
    (q : Heat.Paired B.H (tiny 60)) (s : Heat.Paired B.G (tiny 60))
    (h : Thermal.Ready (ATCutPad.Independent.padded B).H β)
    (k : Thermal.Ready (ATCutPad.Independent.padded B).G β)
    (hd : 128*δ ≤ β) (hb : β ≤ tiny 60) (hz : η ≤ tiny 15) : False :=
  ATCutTwirl.impossible providesSix Six.good g q s h k hd
    (hb.trans (by norm_num [tiny,ShortWalk.power,Six.test,Six.tuned])) hz

end MIPStar.Connes.ATCutMassFit
