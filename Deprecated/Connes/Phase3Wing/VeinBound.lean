import Connes.Phase3Wing.VeinBound
import Deprecated.Connes.Phase3Wing.CleanReturn
import Deprecated.Connes.Phase3Wing.NestResult
import Deprecated.Connes.Phase3Wing.CleanFinish
import Deprecated.Connes.Phase3Wing.TrussStripe

/-! Declarations formerly in `Connes.Phase3Wing.VeinBound` that no main theorem uses. -/

/-! Use the direct right-projection transport and both stages of
directional estimates. All rounding to dyadic prices is done here. -/
namespace MIPStar.Connes.Phase3Wing.Vein
open Matrix AltPort Square Crown Prism BlockWing.Span
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {r d k : ℕ} {T : Rect d k} {δ : ℝ} {Q : Clip.Bits 61 k} {X : Fin 98 → Square.Obs d}

theorem routed_of (h : ¬ Phase3Gap.Point.Witness (tiny r)) :
    Tradeoff.SingleRect.Result Tradeoff.SingleWing.game 13 16 (2*r+110) := by
  rw [show 2*r+110 = (r+42+9)*2+8 by omega]
  exact routed_from (obstruction h) (by omega)

theorem nested_of (h : ¬ Phase3Gap.Point.Witness (tiny r)) : Nest.Result Nest.game (2*r+126) := by
  rw [show 2*r+126 = (r+42+19)*2+4 by omega]
  exact Nest.close (by omega) (obstruction h)

end MIPStar.Connes.Phase3Wing.Vein
