import Deprecated.Connes.Phase3Gap.PointOffers
import Deprecated.Connes.Phase3Small.BeamGames
import Deprecated.Connes.Phase3Small.GullClosed
import Deprecated.Connes.Phase3Small.WrenClosed
import Deprecated.Connes.Phase3Small.FinchClosed
import Deprecated.Connes.Phase3Small.TernClosed

namespace MIPStar.Connes.Phase3Small
namespace Quill

theorem point_of {r b : ℕ} {C : ℝ}
    (read : Phase3Gap.Point.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(118000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Phase3Gap.Point.Witness (Crown.tiny r)) :
    Duo.Result small 50 50 (2*r+b) :=
  Phase3Gap.Point.code (w:=mask) (s:=sheet) (e:=enc) (o:=QuillPayload.board)
    (c:=Braid.Frame.table) (a:=118000) (C:=C) (b:=b) (r:=r)
    (Beam.standard_offer (w:=mask) (s:=sheet) (o:=QuillPayload.board)
      (c:=Braid.Frame.table) (a:=118000) centers paths beamProfile
    (fun D ht => Beam.Read.restore D layout Beam.quill QuillPayload.valid ht))
    read (by linarith only [hc]) hb h wins

#print axioms point_of
end Quill

namespace Lark

theorem point_of {r b : ℕ} {C : ℝ}
    (read : Phase3Gap.Point.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(118000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Phase3Gap.Point.Witness (Crown.tiny r)) :
    Duo.Result small 50 51 (2*r+b) :=
  Phase3Gap.Point.code (w:=mask) (s:=sheet) (e:=enc) (o:=LarkPayload.board)
    (c:=Braid.Frame.table) (a:=118000) (C:=C) (b:=b) (r:=r)
    (Beam.standard_offer (w:=mask) (s:=sheet) (o:=LarkPayload.board)
      (c:=Braid.Frame.table) (a:=118000) centers paths beamProfile
    (fun D ht => Beam.Read.restore D layout Beam.lark LarkPayload.valid ht))
    read (by linarith only [hc]) hb h wins

#print axioms point_of
end Lark
namespace Gull
theorem point_of {r b : ℕ} {C : ℝ}
    (read : Phase3Gap.Point.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(118000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Phase3Gap.Point.Witness (Crown.tiny r)) :
    Duo.Result small 50 49 (2*r+b) :=
  Phase3Gap.Point.code (w:=mask) (s:=sheet) (e:=enc) (o:=GullPayload.board)
    (c:=Braid.Frame.table) (a:=118000) (C:=C) (b:=b) (r:=r)
    (Beam.via_offer (w:=mask) (s:=sheet) (o:=GullPayload.board)
      (c:=Braid.Frame.table) (a:=118000) centers paths fits
    (fun D ht => Beam.Read.restore_axis D layout checked GullPayload.valid ht))
    read (by linarith only [hc]) hb h wins

#print axioms point_of
end Gull
namespace Wren
theorem point_of {r b : ℕ} {C : ℝ}
    (read : Phase3Gap.Point.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(118000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Phase3Gap.Point.Witness (Crown.tiny r)) :
    Duo.Result small 50 48 (2*r+b) :=
  Phase3Gap.Point.code (w:=mask) (s:=sheet) (e:=enc) (o:=WrenPayload.board)
    (c:=Braid.Frame.table) (a:=118000) (C:=C) (b:=b) (r:=r)
    (Beam.via_offer (w:=mask) (s:=sheet) (o:=WrenPayload.board)
      (c:=Braid.Frame.table) (a:=118000) centers paths fits
    (fun D ht => Beam.Read.restore_axis D layout checked WrenPayload.valid ht))
    read (by linarith only [hc]) hb h wins

#print axioms point_of
end Wren
namespace Finch
theorem point_of {r b : ℕ} {C : ℝ}
    (read : Phase3Gap.Point.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(118000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Phase3Gap.Point.Witness (Crown.tiny r)) :
    Duo.Result small 50 47 (2*r+b) :=
  Phase3Gap.Point.code (w:=mask) (s:=sheet) (e:=enc) (o:=FinchPayload.board)
    (c:=Braid.Frame.table) (a:=118000) (C:=C) (b:=b) (r:=r)
    (Beam.via_offer (w:=mask) (s:=sheet) (o:=FinchPayload.board)
      (c:=Braid.Frame.table) (a:=118000) centers paths fits
    (fun D ht => Beam.Read.restore_axis D layout checked FinchPayload.valid ht))
    read (by linarith only [hc]) hb h wins

#print axioms point_of
end Finch
namespace Tern
theorem point_of {r b : ℕ} {C : ℝ}
    (read : Phase3Gap.Point.Reading Braid.Frame.table C) (hc : 8 ≤ C)
    (hb : 9*(118000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Phase3Gap.Point.Witness (Crown.tiny r)) :
    Duo.Result small 50 46 (2*r+b) :=
  Phase3Gap.Point.code (w:=mask) (s:=sheet) (e:=enc) (o:=TernPayload.board)
    (c:=Braid.Frame.table) (a:=118000) (C:=C) (b:=b) (r:=r)
    (Beam.Tilted.tilted_offer (w:=mask) (s:=sheet) (o:=TernPayload.board)
      (c:=Braid.Frame.table) (a:=118000) centers paths fits
    (fun D ht => Beam.Tilted.Read.restore_axis D layout checked TernPayload.valid ht))
    read (by linarith only [hc]) hb h wins

#print axioms point_of
end Tern
end MIPStar.Connes.Phase3Small

namespace MIPStar.Connes.Phase3Gap.DPrice.BoardD
open Phase3Small Square Crown
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem point_of {r b : ℕ} {C : ℝ}
    (read : Point.Reading Braid.Frame.table C) (hc : 858000 ≤ 95000*C)
    (hb : 9*(95000*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny r)) :
    Duo.Result Double.First.small 61 58 (2*r+b) := by
  apply Double.result Double.First.wins
  change (Double.game Double.First.w old base 61 58).toGame.qValue ≤ _
  rw [← (Double.labels Double.First.w old base 61 58).q_eq,← same]
  exact Point.sound_frame (w:=mask) (s:=sheet) (o:=base) (c:=Braid.Frame.table) (a:=95000)
    (C:=C) (b:=b) (r:=r) (desk_offer (w:=mask) (s:=sheet) (o:=base)
      (c:=Braid.Frame.table) (a:=95000) centers paths priced
    (fun D ht => DPrice.Read.restore_axis D valid price Weft.Equal.valid ht))
    _ _ read hc hb h

#print axioms point_of
end MIPStar.Connes.Phase3Gap.DPrice.BoardD
