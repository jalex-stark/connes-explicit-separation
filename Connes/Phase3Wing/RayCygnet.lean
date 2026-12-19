import Connes.Phase3Small.TwigOffer
import Connes.Phase3Wing.RayOffer
import Connes.Phase3Small.CygnetPointRate

namespace MIPStar.Connes.Phase3Wing.Ray.Cygnet
open Phase3Small Phase3Small.Cygnet
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768
theorem point_of {r b : ℕ} {C : ℝ}
    (read : Phase3Gap.Point.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(233564705095680*C)^2 ≤ (2:ℝ)^b) (h : ¬ Phase3Gap.Point.Witness (Crown.tiny r)) :
    Duo.Result small 43 43 (2*r+b) :=
  Ray.code (w:=mask) (s:=sheet) (e:=enc) (o:=CygnetPayload.board)
    (c:=Braid.Frame.table) (a:=233564705095680) (C:=C) (b:=b) (r:=r)
    (Ray.tilted_offer (w:=mask) (s:=sheet) (o:=CygnetPayload.board)
      (c:=Braid.Frame.table) (a:=324395423744000) centers paths fits
      (fun D ht => by
        simpa only [show ∀ γ : ℝ, 43288*(6416*(2*↑(584000:ℕ)*γ)) = 324395423744000*γ by
          intro γ; push_cast; ring] using
          (Twig.offer (Harbor.tilt D) (point_support _) checked CygnetPayload.clipped fine ht)))
    (by norm_num) read (by linarith only [hc]) hb h wins

#print axioms checked
#print axioms point_support
#print axioms point_of
end MIPStar.Connes.Phase3Wing.Ray.Cygnet
