import Connes.Phase3Gap.SunOffer
import Connes.Phase3Small.FalconFern

namespace MIPStar.Connes.Phase3Small.FalconFern
open Falcon
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
theorem sun_of {r b : ℕ} {C : ℝ}
    (read : Phase3Gap.Point.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(466560*C)^2 ≤ (2:ℝ)^b) (h : ¬ Phase3Gap.Point.Witness (Crown.tiny r)) :
    Duo.Result small 47 46 (2*r+b) :=
  Phase3Wing.Ray.code (w:=mask) (s:=sheet) (e:=enc) (o:=FalconPayload.board)
    (c:=Braid.Frame.table) (a₀:=648000) (a:=466560) (C:=C) (b:=b) (r:=r)
    (Beam.sun (w:=mask) (s:=sheet) (o:=FalconPayload.board)
      (c:=Braid.Frame.table) (a:=648000) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(324000:ℕ) = 648000 by norm_num] using
      (Fern.restore_axis (Harbor.steady D) layout checked FalconPayload.valid ht)))
    (by norm_num) read (by linarith only [hc]) hb h wins

#print axioms sun_of
end MIPStar.Connes.Phase3Small.FalconFern
