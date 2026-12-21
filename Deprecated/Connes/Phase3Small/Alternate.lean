import Deprecated.Connes.Phase3Small.AlternateReady

namespace MIPStar.Connes.Phase3Small

private theorem pose {g : CGame} {l t r e : ℕ} (a : Duo.Result g l t r) (hr : r=e) :
    Duo.Result g l t e := hr ▸ a

namespace Quill

theorem shifted_of {r b : ℕ} (f : Weft.Forces QuillPayload.board b)
    (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 50 50 (Weighted.bits .eight r b) :=
  SwitchRow.code (w:=mask) (s:=sheet) (e:=enc) (b:=b) (r:=r) centers paths ready layout f h wins

theorem shifted : Duo.Result small 50 50 526 :=
  pose (shifted_of (r:=192) (b:=34) QuillPayload.forces Carry.no) (by decide)

#print axioms shifted_of
#print axioms shifted
end Quill

namespace Lark

theorem shifted_of {r b : ℕ} (f : Weft.Forces LarkPayload.board b)
    (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 50 51 (Weighted.bits .eight r b) :=
  SwitchRow.code (w:=mask) (s:=sheet) (e:=enc) (b:=b) (r:=r) centers paths ready layout f h wins

theorem shifted : Duo.Result small 50 51 526 :=
  pose (shifted_of (r:=192) (b:=34) LarkPayload.forces Carry.no) (by decide)

#print axioms shifted_of
#print axioms shifted
end Lark

end MIPStar.Connes.Phase3Small
