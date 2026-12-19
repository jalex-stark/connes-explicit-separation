import Connes.Phase3Wing.RayOffer
import Connes.Phase3Wing.KnollPipitRead
import Connes.Phase3Wing.KnollPipitCert

namespace MIPStar.Connes.Phase3Wing.Ray.Pipit
open Phase3Small Phase3Small.Pipit
open Knoll.Pipit
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
theorem point_of {r b : ℕ} {C : ℝ}
    (read : Phase3Gap.Point.Reading Braid.Frame.table C) (hc : 2 ≤ C)
    (hb : 9*(552960*C)^2 ≤ (2:ℝ)^b) (h : ¬ Phase3Gap.Point.Witness (Crown.tiny r)) :
    Duo.Result small 45 45 (2*r+b) :=
  Ray.code (w:=mask) (s:=sheet) (e:=enc) (o:=PipitPayload.board)
    (c:=Braid.Frame.table) (a:=552960) (C:=C) (b:=b) (r:=r)
    (Ray.tilted_offer (w:=mask) (s:=sheet) (o:=PipitPayload.board)
      (c:=Braid.Frame.table) (a:=768000) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(384000:ℕ) = 768000 by norm_num] using
      (Knoll.Pipit.restore_axis (Harbor.tilt D) format layout checked PipitPayload.valid ht)))
    (by norm_num) read (by linarith only [hc]) hb h wins

#print axioms point_of
end MIPStar.Connes.Phase3Wing.Ray.Pipit
