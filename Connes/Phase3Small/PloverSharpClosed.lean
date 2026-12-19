import Connes.Phase3Small.Plover
import Connes.Phase3Small.HarborRead

namespace MIPStar.Connes.Phase3Small.PloverSharp
open Plover

set_option maxHeartbeats 5500000
set_option maxRecDepth 32768
theorem checked : Harbor.Ready (w:=mask) false centers sheet PloverPayload.plan Braid.Frame.table old 111000 :=
  by decide +kernel

theorem beam_of {r b : ℕ} {C : ℝ}
    (read : Tide.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(222000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 49 48 (2*r+b) :=
  Beam.via_code (a:=222000) (w:=mask) (s:=sheet) (e:=enc) (o:=PloverPayload.board)
    (b:=b) (r:=r) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(111000:ℕ) = 222000 by norm_num] using
      (Harbor.restore_axis (Harbor.steady D) layout checked PloverPayload.valid ht))
    read (by linarith only [hc]) hb h wins

#print axioms checked
#print axioms beam_of
end MIPStar.Connes.Phase3Small.PloverSharp
