import Deprecated.Connes.Phase3Small.TideBound
import Deprecated.Connes.Phase3Small.TideReady

namespace MIPStar.Connes.Phase3Small
namespace Quill

theorem raw_of {r b : ℕ} {C : ℝ}
    (read : Tide.Reading Braid.Frame.table C) (hc : 4 ≤ C)
    (hb : 9*(324000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 50 50 (2*r+b) :=
  Tide.code (w:=mask) (s:=sheet) (e:=enc) (o:=QuillPayload.board)
    (b:=b) (r:=r) centers paths profile
    (fun D ht => Tide.recover D layout ready2 QuillPayload.valid paid ht)
    read (by linarith only [hc]) hb h wins

#print axioms raw_of
end Quill

namespace Lark

theorem raw_of {r b : ℕ} {C : ℝ}
    (read : Tide.Reading Braid.Frame.table C) (hc : 4 ≤ C)
    (hb : 9*(324000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 50 51 (2*r+b) :=
  Tide.code (w:=mask) (s:=sheet) (e:=enc) (o:=LarkPayload.board)
    (b:=b) (r:=r) centers paths profile
    (fun D ht => Tide.recover D layout ready2 LarkPayload.valid paid ht)
    read (by linarith only [hc]) hb h wins

#print axioms raw_of
end Lark
end MIPStar.Connes.Phase3Small
