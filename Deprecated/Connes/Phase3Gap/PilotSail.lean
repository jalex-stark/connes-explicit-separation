import Connes.Phase3Gap.PilotTransport
import Deprecated.Connes.Phase3Small.SailOffer
import Deprecated.Connes.Phase3Wing.RayOffer
import Deprecated.Connes.Phase3Small.CygnetPointRate

namespace MIPStar.Connes.Phase3Small.Sail
open Phase3Wing Phase3Small.Cygnet
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768
theorem point_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 8 ≤ C)
    (hb : 9*(5395599360*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result small 43 43 (2*r+b) :=
  Ray.exclude_code (w:=mask) (s:=sheet) (e:=enc) (o:=CygnetPayload.board)
    (c:=Braid.Frame.table) (a:=5395599360) (C:=C) (b:=b) (r:=r)
    (Ray.tilted_offer (w:=mask) (s:=sheet) (o:=CygnetPayload.board)
      (c:=Braid.Frame.table) (a:=7493888000) centers paths fits
      (fun D ht => by
        simpa only [show ∀ γ : ℝ, 6416*(2*↑(584000:ℕ)*γ) = 7493888000*γ by
          intro γ; push_cast; ring] using
          (Sail.offer (Harbor.tilt D) (point_support _) checked CygnetPayload.clipped fine ht)))
    (by norm_num) read (by linarith only [hc]) hb wins

end MIPStar.Connes.Phase3Small.Sail
