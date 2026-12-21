import Deprecated.Connes.Phase3Small.FalconFernBase
import Deprecated.Connes.Phase3Small.Falcon
import Deprecated.Connes.Phase3Gap.PointForce
import Deprecated.Connes.Phase3Gap.Bridge
import Deprecated.Connes.Phase3Gap.Payload

/-! Declarations formerly in `Connes.Phase3Small.FalconFern` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Small.FalconFern
open Falcon

set_option maxHeartbeats 5500000
set_option maxRecDepth 32768

theorem beam_of {r b : ℕ} {C : ℝ}
    (read : Tide.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(648000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 47 46 (2*r+b) :=
  Beam.via_code (a:=648000) (w:=mask) (s:=sheet) (e:=enc) (o:=FalconPayload.board)
    (b:=b) (r:=r) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(324000:ℕ) = 648000 by norm_num] using
      (Fern.restore_axis (Harbor.steady D) layout checked FalconPayload.valid ht))
    read (by linarith only [hc]) hb h wins

end MIPStar.Connes.Phase3Small.FalconFern
