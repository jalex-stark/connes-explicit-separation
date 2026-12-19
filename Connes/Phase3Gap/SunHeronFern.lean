import Connes.Phase3Gap.SunOffer
import Connes.Phase3Small.HeronFern

namespace MIPStar.Connes.Phase3Small.HeronFern
open Heron
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
theorem sun_of {r b : ℕ} {C : ℝ}
    (read : Phase3Gap.Point.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(594720*C)^2 ≤ (2:ℝ)^b) (h : ¬ Phase3Gap.Point.Witness (Crown.tiny r)) :
    Duo.Result small 46 45 (2*r+b) :=
  Phase3Wing.Ray.code (w:=mask) (s:=sheet) (e:=enc) (o:=HeronPayload.board)
    (c:=Braid.Frame.table) (a₀:=826000) (a:=594720) (C:=C) (b:=b) (r:=r)
    (Phase3Wing.Ray.tilted_offer (w:=mask) (s:=sheet) (o:=HeronPayload.board)
      (c:=Braid.Frame.table) (a:=826000) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(413000:ℕ) = 826000 by norm_num] using
      (Fern.restore_axis (Harbor.tilt D) layout checked HeronPayload.valid ht)))
    (by norm_num) read (by linarith only [hc]) hb h wins

#print axioms sun_of
end MIPStar.Connes.Phase3Small.HeronFern
