import Connes.FluxFit.Final
import Deprecated.Connes.ThermalPotential
import Deprecated.Connes.SignWalk.Main
import Deprecated.Connes.ShortBand.Global
import Deprecated.Connes.CapPrice.Pooled
import Deprecated.Connes.RaceMatch.Mixing
import Deprecated.Connes.JointTest.Seed
import Deprecated.Connes.SlopeCut.Path
import Deprecated.Connes.FreshGap.Retrieval

/-! Declarations formerly in `Connes.FluxFit.Final` that no main theorem uses. -/

/-! The two marked applications with their separate numerical budgets. -/
namespace MIPStar.Connes.FluxFit
open Terminal Crown

theorem pairedSix {d : ℕ} [NeZero d] {δ η β : ℝ} {B : Weighted.Six d} (g : B.Inputs δ η)
    (q : Thermal.Paired B.H (tiny 65)) (s : Thermal.Paired B.G (tiny 65))
    (h : Thermal.Ready (Relax.Independent.padded B).H β)
    (k : Thermal.Ready (Relax.Independent.padded B).G β)
    (hd : 128*δ ≤ β) (hb : β ≤ tiny 65) (hz : η ≤ tiny 15) : False :=
  SignWalk.impossible providesSix Six.good g q s h k hd
    (hb.trans (by norm_num [tiny,ShortWalk.power,Six.tuned])) hz

end MIPStar.Connes.FluxFit
