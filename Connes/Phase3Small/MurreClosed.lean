import Connes.Phase3Small.Murre
import Connes.Phase3Small.HarborRead

namespace MIPStar.Connes.Phase3Small.Murre

set_option maxHeartbeats 5500000
set_option maxRecDepth 32768
theorem checked : Harbor.Ready (w:=mask) true centers sheet MurrePayload.plan Braid.Frame.table old 109000 :=
  by decide +kernel

theorem beam_of {r b : ℕ} {C : ℝ}
    (read : Tide.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(218000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 50 45 (2*r+b) :=
  Beam.Tilted.via_code (a:=218000) (w:=mask) (s:=sheet) (e:=enc) (o:=MurrePayload.board)
    (b:=b) (r:=r) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(109000:ℕ) = 218000 by norm_num] using
      (Harbor.restore_axis (Harbor.tilt D) layout checked MurrePayload.valid ht))
    read (by linarith only [hc]) hb h wins

#print axioms checked
#print axioms beam_of
end MIPStar.Connes.Phase3Small.Murre
