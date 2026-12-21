import Deprecated.Connes.Phase3Small.MurreClosedBase
import Deprecated.Connes.Phase3Small.TiltRead
import Deprecated.Connes.Phase3Small.FeatherRead
import Deprecated.Connes.Phase3Small.Fletch
import Deprecated.Connes.Phase3Small.MurrePayload

/-! Declarations formerly in `Connes.Phase3Small.MurreClosed` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Small.Murre

set_option maxHeartbeats 5500000
set_option maxRecDepth 32768

theorem beam_of {r b : ℕ} {C : ℝ}
    (read : Tide.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(218000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 50 45 (2*r+b) :=
  Beam.Tilted.via_code (a:=218000) (w:=mask) (s:=sheet) (e:=enc) (o:=MurrePayload.board)
    (b:=b) (r:=r) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(109000:ℕ) = 218000 by norm_num] using
      (Harbor.restore_axis (Harbor.tilt D) layout checked MurrePayload.valid ht))
    read (by linarith only [hc]) hb h wins

end MIPStar.Connes.Phase3Small.Murre
