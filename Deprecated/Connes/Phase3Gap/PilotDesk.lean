import Connes.Phase3Gap.PilotDesk
import Deprecated.Connes.Phase3Gap.SunOffer
import Deprecated.Connes.Phase3Small.KiteSharpClosed
import Deprecated.Connes.Phase3Small.PloverSharpClosed
import Deprecated.Connes.Phase3Small.MurreClosed
import Deprecated.Connes.Phase3Small.AukClosed
import Deprecated.Connes.Phase3Small.FalconFern
import Deprecated.Connes.Phase3Small.HeronFern

/-! Declarations formerly in `Connes.Phase3Gap.PilotDesk` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Gap.DPrice.BoardD
open Phase3Small Square Crown
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem sun_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 858000 ≤ 68400*C)
    (hb : 9*(68400*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result Double.First.small 61 58 (2*r+b) := by
  apply Double.result Double.First.wins
  change (Double.game Double.First.w old base 61 58).toGame.qValue ≤ _
  rw [← (Double.labels Double.First.w old base 61 58).q_eq,← same]
  exact Phase3Wing.Ray.exclude_frame (w:=mask) (s:=sheet) (o:=base) (c:=Braid.Frame.table) (a₀:=95000) (a:=68400)
    (C:=C) (b:=b) (r:=r) (sun (w:=mask) (s:=sheet) (o:=base)
      (c:=Braid.Frame.table) (a:=95000) centers paths priced
    (fun D ht => DPrice.Read.restore_axis D valid price Weft.Equal.valid ht))
    (by norm_num) _ _ read hc hb

#print axioms sun_at
end MIPStar.Connes.Phase3Gap.DPrice.BoardD

namespace MIPStar.Connes.Phase3Small.KiteSharp
open Kite
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

end MIPStar.Connes.Phase3Small.KiteSharp

namespace MIPStar.Connes.Phase3Small.PloverSharp
open Plover
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

end MIPStar.Connes.Phase3Small.PloverSharp

namespace MIPStar.Connes.Phase3Small.Murre
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

end MIPStar.Connes.Phase3Small.Murre

namespace MIPStar.Connes.Phase3Small.Auk
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

end MIPStar.Connes.Phase3Small.Auk

namespace MIPStar.Connes.Phase3Small.FalconFern
open Falcon
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

end MIPStar.Connes.Phase3Small.FalconFern

namespace MIPStar.Connes.Phase3Small.HeronFern
open Heron
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

end MIPStar.Connes.Phase3Small.HeronFern
