import Deprecated.Connes.Phase3Small.BeamBound

namespace MIPStar.Connes.Phase3Small
namespace Quill

theorem beam_of {r b : ℕ} {C : ℝ}
    (read : Tide.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(118000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 50 50 (2*r+b) :=
  Beam.code (w:=mask) (s:=sheet) (e:=enc) (o:=QuillPayload.board)
    (b:=b) (r:=r) centers paths beamProfile
    (fun D ht => Beam.Read.restore D layout Beam.quill QuillPayload.valid ht)
    read (by linarith only [hc]) hb h wins

#print axioms beam_of
end Quill

namespace Lark

theorem beam_of {r b : ℕ} {C : ℝ}
    (read : Tide.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(118000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Crown.Witness (Crown.tiny r)) :
    Duo.Result small 50 51 (2*r+b) :=
  Beam.code (w:=mask) (s:=sheet) (e:=enc) (o:=LarkPayload.board)
    (b:=b) (r:=r) centers paths beamProfile
    (fun D ht => Beam.Read.restore D layout Beam.lark LarkPayload.valid ht)
    read (by linarith only [hc]) hb h wins

#print axioms beam_of
end Lark
end MIPStar.Connes.Phase3Small
