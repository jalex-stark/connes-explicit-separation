import Connes.Tradeoff.SingleWing
import Connes.Pack.Perfect

/-! Exact row count and commuting strategy before the single-square routing. -/
namespace MIPStar.Connes.BlockWing.Span
open Pack
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem rect_mass : (sheet scheme).pairs.length = 185 := by decide +kernel

theorem rect_sizes : smaller.nX = 49 ∧ smaller.nY = 61 ∧ smaller.nA = 4 ∧
    smaller.nB = 2 ∧ smaller.weights.length = 185 :=
  ⟨rfl,rfl,rfl,rfl,(sheet scheme).mass.trans rect_mass⟩

theorem rect_one : smaller.coValue = 1 := by
  obtain ⟨G, _, ⟨t⟩⟩ := Twine.solution
  obtain ⟨Z⟩ := Pack.source honest Twine.Pins.valid t.base.nontrivial t.base.involution
    t.base.central (Twine.Frame.magic t) (Twine.Frame.fits t)
  exact Z.small_perfect paired

#print axioms rect_mass
#print axioms rect_sizes
#print axioms rect_one
end MIPStar.Connes.BlockWing.Span
