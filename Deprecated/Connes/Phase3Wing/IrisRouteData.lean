import Deprecated.Connes.Phase3Wing.IrisRouteDataBase
import Deprecated.Connes.Phase3Wing.IrisCheck
import Deprecated.Connes.DuoEncode
import Deprecated.Connes.WideStripe
import Deprecated.Connes.MuxMain
import Deprecated.Connes.Binary.Main

/-! Declarations formerly in `Connes.Phase3Wing.IrisRouteData` that no main theorem uses. -/

/-! Fit all sixty columns into a single Mermin–Peres layer with
no copies. The full compatibility condition is decided on the payload. -/
namespace MIPStar.Connes.Phase3Wing.IrisRoute
open Square Crown Tradeoff.SingleRect
set_option maxRecDepth 65536
set_option maxHeartbeats 7600000

theorem unit_weights (x : Fin 13) (y : Fin 15) : game.toGame.w x y = 1 :=
  plan.cgame_weight Iris.scheme x y

end MIPStar.Connes.Phase3Wing.IrisRoute
