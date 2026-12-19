import Connes.Phase3Small.Auk
import Connes.Phase3Small.LoftRead

namespace MIPStar.Connes.Phase3Small.Auk

set_option maxHeartbeats 5500000
set_option maxRecDepth 32768
theorem checked : Loft.Ready (w:=mask) false centers sheet AukPayload.plan Braid.Frame.table old 115000 :=
  by decide +kernel

theorem beam_of {r b : ℕ} {C : ℝ}
    (read : Tide.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(230000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 48 48 (2*r+b) :=
  Beam.via_code (a:=230000) (w:=mask) (s:=sheet) (e:=enc) (o:=AukPayload.board)
    (b:=b) (r:=r) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(115000:ℕ) = 230000 by norm_num] using
      (Loft.restore_axis (Harbor.steady D) layout checked AukPayload.valid ht))
    read (by linarith only [hc]) hb h wins

#print axioms checked
#print axioms beam_of
end MIPStar.Connes.Phase3Small.Auk
