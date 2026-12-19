import Connes.Phase3Wing.RayOffer
import Connes.Phase3Small.KestrelPointRate

namespace MIPStar.Connes.Phase3Wing.Ray.Kestrel
open Phase3Small Phase3Small.Kestrel
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768
theorem point_of {r b : ℕ} {C : ℝ}
    (read : Phase3Gap.Point.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(840960*C)^2 ≤ (2:ℝ)^b) (h : ¬ Phase3Gap.Point.Witness (Crown.tiny r)) :
    Duo.Result small 44 44 (2*r+b) :=
  Ray.code (w:=mask) (s:=sheet) (e:=enc) (o:=KestrelPayload.board)
    (c:=Braid.Frame.table) (a:=840960) (C:=C) (b:=b) (r:=r)
    (Ray.tilted_offer (w:=mask) (s:=sheet) (o:=KestrelPayload.board)
      (c:=Braid.Frame.table) (a:=1168000) centers paths fits
      (fun D ht => by
        simpa only [show (2:ℝ)*↑(584000:ℕ) = 1168000 by norm_num] using
          (Stem.restore_axis (Harbor.tilt D) (point_support _) point_checked KestrelPayload.valid ht)))
    (by norm_num) read (by linarith only [hc]) hb h wins

#print axioms point_checked
#print axioms point_support
#print axioms point_of
end MIPStar.Connes.Phase3Wing.Ray.Kestrel
