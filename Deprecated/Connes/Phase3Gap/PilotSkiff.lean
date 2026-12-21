import Connes.Phase3Gap.PilotTransport
import Deprecated.Connes.Phase3Small.SkiffDelivery
import Deprecated.Connes.Phase3Wing.RayOffer
import Deprecated.Connes.Phase3Small.SkiffRate

namespace MIPStar.Connes.Phase3Small.Skiff
open Phase3Wing
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768
theorem point_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 8 ≤ C)
    (hb : 9*(87036484662196803993600*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result small 42 43 (2*r+b) :=
  Ray.exclude_code (w:=mask) (s:=sheet) (e:=enc) (o:=SkiffPayload.board)
    (c:=Braid.Frame.table) (a:=87036484662196803993600) (C:=C) (b:=b) (r:=r)
    (Ray.tilted_offer (w:=mask) (s:=sheet) (o:=SkiffPayload.board)
      (c:=Braid.Frame.table) (a:=120884006475273338880000) centers paths fits
      (fun D ht => by
        simpa only [show ∀ γ : ℝ, 103496580886364160*(2*↑(584000:ℕ)*γ) = 120884006475273338880000*γ by
          intro γ; push_cast; ring] using
          (deliver (Crew.start Deck.frame (Harbor.tilt D) (point_support _) checked SkiffPayload.clipped fine ht))))
    (by norm_num) read (by linarith only [hc]) hb wins

end MIPStar.Connes.Phase3Small.Skiff
