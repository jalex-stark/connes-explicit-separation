import Deprecated.Connes.Phase3Gap.BlendTurn
import Deprecated.Connes.Phase3Gap.BayGameBase
import Deprecated.Connes.Phase3Gap.TwillGameBase

namespace MIPStar.Connes.Phase3Gap.Blend
set_option maxHeartbeats 14000000
set_option maxRecDepth 65536

theorem bay : safe LoomBoard.plan Saber.table Bay.rules LoomBoard.partner := by decide +kernel
theorem twill : safe TwillBoard.plan Saber.table Twill.rules TwillBoard.partner := by decide +kernel

end MIPStar.Connes.Phase3Gap.Blend
