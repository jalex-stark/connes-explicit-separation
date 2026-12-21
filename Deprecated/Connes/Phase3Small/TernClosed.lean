import Deprecated.Connes.Phase3Small.Tern
import Deprecated.Connes.Phase3Small.TiltRead
import Deprecated.Connes.Phase3Small.TernPayload

namespace MIPStar.Connes.Phase3Small.Tern

set_option maxHeartbeats 5500000
set_option maxRecDepth 32768
theorem checked : Beam.Tilted.Supports (w:=mask) centers sheet TernPayload.plan Braid.Frame.table :=
  by decide +kernel

theorem beam_of {r b : ℕ} {C : ℝ}
    (read : Tide.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(118000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 50 46 (2*r+b) :=
  Beam.Tilted.via_code (w:=mask) (s:=sheet) (e:=enc) (o:=TernPayload.board)
    (b:=b) (r:=r) centers paths fits
    (fun D ht => Beam.Tilted.Read.restore_axis D layout checked TernPayload.valid ht)
    read (by linarith only [hc]) hb h wins

end MIPStar.Connes.Phase3Small.Tern
