import Deprecated.Connes.Phase3Gap.PilotRayBase
import Deprecated.Connes.Phase3Small.TwigOffer
import Deprecated.Connes.Phase3Small.KestrelBill
import Deprecated.Connes.Phase3Small.StemGame
import Deprecated.Connes.Phase3Wing.GlazeOffer
import Deprecated.Connes.Phase3Wing.RayTransport
import Deprecated.Connes.Phase3Small.FinchPayload
import Deprecated.Connes.Phase3Small.PipitPayload
import Deprecated.Connes.Phase3Small.RookPayload
import Deprecated.Connes.Phase3Small.GullPayload
import Deprecated.Connes.Phase3Small.TernPayload
import Deprecated.Connes.Phase3Small.WrenPayload

/-! Declarations formerly in `Connes.Phase3Gap.PilotRay` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Wing.Ray.Games
open Phase3Small Phase3Gap Crown Glaze
set_option maxHeartbeats 500000
set_option maxRecDepth 32768

end MIPStar.Connes.Phase3Wing.Ray.Games

namespace MIPStar.Connes.Phase3Wing.Ray.Pipit
open Phase3Small Phase3Small.Pipit
open Knoll.Pipit
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

end MIPStar.Connes.Phase3Wing.Ray.Pipit

namespace MIPStar.Connes.Phase3Wing.Ray.Rook
open Phase3Small Phase3Small.Rook
open Knoll.Rook
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768

end MIPStar.Connes.Phase3Wing.Ray.Rook

namespace MIPStar.Connes.Phase3Wing.Ray.Kestrel
open Phase3Small Phase3Small.Kestrel
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

end MIPStar.Connes.Phase3Wing.Ray.Kestrel

namespace MIPStar.Connes.Phase3Wing.Ray.Merlin
open Phase3Small Phase3Small.Merlin
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

end MIPStar.Connes.Phase3Wing.Ray.Merlin

namespace MIPStar.Connes.Phase3Wing.Ray.Cygnet
open Phase3Small Phase3Small.Cygnet
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768
theorem point_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 8 ≤ C)
    (hb : 9*(233564705095680*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result small 43 43 (2*r+b) :=
  Ray.exclude_code (w:=mask) (s:=sheet) (e:=enc) (o:=CygnetPayload.board)
    (c:=Braid.Frame.table) (a:=233564705095680) (C:=C) (b:=b) (r:=r)
    (Ray.tilted_offer (w:=mask) (s:=sheet) (o:=CygnetPayload.board)
      (c:=Braid.Frame.table) (a:=324395423744000) centers paths fits
      (fun D ht => by
        simpa only [show ∀ γ : ℝ, 43288*(6416*(2*↑(584000:ℕ)*γ)) = 324395423744000*γ by
          intro γ; push_cast; ring] using
          (Twig.offer (Harbor.tilt D) (point_support _) checked CygnetPayload.clipped fine ht)))
    (by norm_num) read (by linarith only [hc]) hb wins

end MIPStar.Connes.Phase3Wing.Ray.Cygnet
