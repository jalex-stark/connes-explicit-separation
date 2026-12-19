import Connes.Phase3Gap.SunOffer
import Connes.Phase3Small.MurreClosed

namespace MIPStar.Connes.Phase3Small.Murre
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
theorem sun_of {r b : ℕ} {C : ℝ}
    (read : Phase3Gap.Point.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(156960*C)^2 ≤ (2:ℝ)^b) (h : ¬ Phase3Gap.Point.Witness (Crown.tiny r)) :
    Duo.Result small 50 45 (2*r+b) :=
  Phase3Wing.Ray.code (w:=mask) (s:=sheet) (e:=enc) (o:=MurrePayload.board)
    (c:=Braid.Frame.table) (a₀:=218000) (a:=156960) (C:=C) (b:=b) (r:=r)
    (Phase3Wing.Ray.tilted_offer (w:=mask) (s:=sheet) (o:=MurrePayload.board)
      (c:=Braid.Frame.table) (a:=218000) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(109000:ℕ) = 218000 by norm_num] using
      (Harbor.restore_axis (Harbor.tilt D) layout checked MurrePayload.valid ht)))
    (by norm_num) read (by linarith only [hc]) hb h wins

#print axioms sun_of
end MIPStar.Connes.Phase3Small.Murre
