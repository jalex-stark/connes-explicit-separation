import Connes.Phase3Gap.BlendTurn
import Connes.Phase3Gap.BayGame
import Connes.Phase3Gap.TwillGame

namespace MIPStar.Connes.Phase3Gap.Blend
set_option maxHeartbeats 14000000
set_option maxRecDepth 65536

theorem bay : safe LoomBoard.plan Saber.table Bay.rules LoomBoard.partner := by decide +kernel
theorem twill : safe TwillBoard.plan Saber.table Twill.rules TwillBoard.partner := by decide +kernel

#print axioms bay
#print axioms twill
end MIPStar.Connes.Phase3Gap.Blend
