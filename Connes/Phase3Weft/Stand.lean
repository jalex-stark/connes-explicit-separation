import Connes.SaberPerfect
import Connes.SquareGame
import Connes.BlockBias.SaberExact

/-! Sample count and commuting strategy for the original Saber game. -/
namespace MIPStar.Connes.Saber
open Square
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem mass : table.samples.length = 158 := by decide

theorem commuting : table.game.coValue = 1 := by
  obtain ⟨G,_,⟨t⟩⟩ := BlockBias.Saber.solution
  exact Board.co_one t.base.nontrivial t.base.involution t.base.central (magic t) (fits t)

#print axioms mass
#print axioms commuting
end MIPStar.Connes.Saber
