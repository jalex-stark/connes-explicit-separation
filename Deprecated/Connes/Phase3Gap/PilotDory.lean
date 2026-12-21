import Connes.Phase3Gap.PilotTransport
import Deprecated.Connes.Phase3Small.DoryDelivery
import Deprecated.Connes.Phase3Wing.RayOffer
import Deprecated.Connes.Phase3Small.SloopRate

namespace MIPStar.Connes.Phase3Small.Dory
open Phase3Wing Sloop
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768
theorem point_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 8 ≤ C)
    (hb : 9*(21972602880*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result small 42 43 (2*r+b) :=
  Ray.exclude_code (w:=mask) (s:=sheet) (e:=enc) (o:=SloopPayload.board)
    (c:=Braid.Frame.table) (a:=21972602880) (C:=C) (b:=b) (r:=r)
    (Ray.tilted_offer (w:=mask) (s:=sheet) (o:=SloopPayload.board)
      (c:=Braid.Frame.table) (a:=30517504000) centers paths fits
      (fun D ht => by
        simpa only [show ∀ γ : ℝ, 26128*(2*↑(584000:ℕ)*γ) = 30517504000*γ by
          intro γ; push_cast; ring] using
          (deliver (Crew.start Oar.frame (Harbor.tilt D) (point_support _) checked SloopPayload.clipped fine ht))))
    (by norm_num) read (by linarith only [hc]) hb wins

end MIPStar.Connes.Phase3Small.Dory
