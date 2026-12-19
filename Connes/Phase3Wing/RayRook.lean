import Connes.Phase3Wing.RayOffer
import Connes.Phase3Wing.KnollRookRead
import Connes.Phase3Wing.KnollRookCert

namespace MIPStar.Connes.Phase3Wing.Ray.Rook
open Phase3Small Phase3Small.Rook
open Knoll.Rook
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
theorem point_of {r b : ℕ} {C : ℝ}
    (read : Phase3Gap.Point.Reading Braid.Frame.table C) (hc : 2 ≤ C)
    (hb : 9*(552960*C)^2 ≤ (2:ℝ)^b) (h : ¬ Phase3Gap.Point.Witness (Crown.tiny r)) :
    Duo.Result small 45 44 (2*r+b) :=
  Ray.code (w:=mask) (s:=sheet) (e:=enc) (o:=RookPayload.board)
    (c:=Braid.Frame.table) (a:=552960) (C:=C) (b:=b) (r:=r)
    (Ray.tilted_offer (w:=mask) (s:=sheet) (o:=RookPayload.board)
      (c:=Braid.Frame.table) (a:=768000) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(384000:ℕ) = 768000 by norm_num] using
      (Knoll.Rook.restore_axis (Harbor.tilt D) format checked RookPayload.valid ht)))
    (by norm_num) read (by linarith only [hc]) hb h wins

#print axioms point_of
end MIPStar.Connes.Phase3Wing.Ray.Rook
