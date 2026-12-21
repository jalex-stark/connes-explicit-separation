import Deprecated.Connes.Phase3Small.Gull
import Deprecated.Connes.Phase3Small.SpurRead
import Deprecated.Connes.Phase3Small.SpurBound
import Deprecated.Connes.Phase3Small.GullPayload

namespace MIPStar.Connes.Phase3Small.Gull

set_option maxHeartbeats 5500000
set_option maxRecDepth 32768
theorem checked : Beam.Supports (w:=mask) centers sheet GullPayload.plan Braid.Frame.table :=
  by decide +kernel

theorem beam_of {r b : ℕ} {C : ℝ}
    (read : Tide.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(118000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 50 49 (2*r+b) :=
  Beam.via_code (w:=mask) (s:=sheet) (e:=enc) (o:=GullPayload.board)
    (b:=b) (r:=r) centers paths fits
    (fun D ht => Beam.Read.restore_axis D layout checked GullPayload.valid ht)
    read (by linarith only [hc]) hb h wins

end MIPStar.Connes.Phase3Small.Gull
