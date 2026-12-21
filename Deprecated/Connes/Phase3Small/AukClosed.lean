import Deprecated.Connes.Phase3Small.AukClosedBase
import Deprecated.Connes.Phase3Small.TiltRead
import Deprecated.Connes.Phase3Small.FeatherRead
import Deprecated.Connes.Phase3Small.Fletch
import Deprecated.Connes.Phase3Small.AukPayload

/-! Declarations formerly in `Connes.Phase3Small.AukClosed` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Small.Auk

set_option maxHeartbeats 5500000
set_option maxRecDepth 32768

theorem beam_of {r b : ℕ} {C : ℝ}
    (read : Tide.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(230000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 48 48 (2*r+b) :=
  Beam.via_code (a:=230000) (w:=mask) (s:=sheet) (e:=enc) (o:=AukPayload.board)
    (b:=b) (r:=r) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(115000:ℕ) = 230000 by norm_num] using
      (Loft.restore_axis (Harbor.steady D) layout checked AukPayload.valid ht))
    read (by linarith only [hc]) hb h wins

end MIPStar.Connes.Phase3Small.Auk
