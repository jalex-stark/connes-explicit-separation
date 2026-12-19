import Connes.Phase3Wing.RayOffer
import Connes.Phase3Wing.GlazeCert

/-! The same encoded games allow a smaller transport constant. -/
namespace MIPStar.Connes.Phase3Wing.Ray.Games
open Phase3Small Phase3Gap Crown Glaze
set_option maxHeartbeats 500000
set_option maxRecDepth 32768

theorem quill_of {r b : ℕ} {C : ℝ}
    (read : Point.Reading Braid.Frame.table C) (hc : 12 ≤ C)
    (hb : 9*(73440*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny r)) :
    Duo.Result Quill.small 50 50 (2*r+b) :=
  Ray.code (w:=Quill.mask) (s:=Quill.sheet) (e:=Quill.enc) (o:=QuillPayload.board)
    (c:=Braid.Frame.table) (a:=73440) (C:=C) (b:=b) (r:=r)
    (Ray.glaze (w:=Quill.mask) (m:=31) (t:=11)
      (s:=Quill.sheet) (u:=QuillPayload.plan) (c:=Braid.Frame.table)
      (of_standard (w:=Quill.mask) Quill.centers Quill.paths Quill.beamProfile) Quill.layout
      Glaze.quill QuillPayload.valid)
    (by norm_num) read (by linarith only [hc]) hb h Quill.wins

#print axioms quill_of

theorem lark_of {r b : ℕ} {C : ℝ}
    (read : Point.Reading Braid.Frame.table C) (hc : 12 ≤ C)
    (hb : 9*(73440*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny r)) :
    Duo.Result Lark.small 50 51 (2*r+b) :=
  Ray.code (w:=Lark.mask) (s:=Lark.sheet) (e:=Lark.enc) (o:=LarkPayload.board)
    (c:=Braid.Frame.table) (a:=73440) (C:=C) (b:=b) (r:=r)
    (Ray.glaze (w:=Lark.mask) (m:=31) (t:=11)
      (s:=Lark.sheet) (u:=LarkPayload.plan) (c:=Braid.Frame.table)
      (of_standard (w:=Lark.mask) Lark.centers Lark.paths Lark.beamProfile) Lark.layout
      Glaze.lark LarkPayload.valid)
    (by norm_num) read (by linarith only [hc]) hb h Lark.wins

#print axioms lark_of

theorem gull_of {r b : ℕ} {C : ℝ}
    (read : Point.Reading Braid.Frame.table C) (hc : 12 ≤ C)
    (hb : 9*(73440*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny r)) :
    Duo.Result Gull.small 50 49 (2*r+b) :=
  Ray.code (w:=Gull.mask) (s:=Gull.sheet) (e:=Gull.enc) (o:=GullPayload.board)
    (c:=Braid.Frame.table) (a:=73440) (C:=C) (b:=b) (r:=r)
    (Ray.glaze (w:=Gull.mask) (m:=31) (t:=11)
      (s:=Gull.sheet) (u:=GullPayload.plan) (c:=Braid.Frame.table)
      (of_spur (w:=Gull.mask) Gull.centers Gull.paths Gull.fits) Gull.layout
      Glaze.gull GullPayload.valid)
    (by norm_num) read (by linarith only [hc]) hb h Gull.wins

#print axioms gull_of

theorem wren_of {r b : ℕ} {C : ℝ}
    (read : Point.Reading Braid.Frame.table C) (hc : 12 ≤ C)
    (hb : 9*(73440*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny r)) :
    Duo.Result Wren.small 50 48 (2*r+b) :=
  Ray.code (w:=Wren.mask) (s:=Wren.sheet) (e:=Wren.enc) (o:=WrenPayload.board)
    (c:=Braid.Frame.table) (a:=73440) (C:=C) (b:=b) (r:=r)
    (Ray.glaze (w:=Wren.mask) (m:=31) (t:=11)
      (s:=Wren.sheet) (u:=WrenPayload.plan) (c:=Braid.Frame.table)
      (of_spur (w:=Wren.mask) Wren.centers Wren.paths Wren.fits) Wren.layout
      Glaze.wren WrenPayload.valid)
    (by norm_num) read (by linarith only [hc]) hb h Wren.wins

#print axioms wren_of

theorem finch_of {r b : ℕ} {C : ℝ}
    (read : Point.Reading Braid.Frame.table C) (hc : 12 ≤ C)
    (hb : 9*(73440*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny r)) :
    Duo.Result Finch.small 50 47 (2*r+b) :=
  Ray.code (w:=Finch.mask) (s:=Finch.sheet) (e:=Finch.enc) (o:=FinchPayload.board)
    (c:=Braid.Frame.table) (a:=73440) (C:=C) (b:=b) (r:=r)
    (Ray.glaze (w:=Finch.mask) (m:=31) (t:=10)
      (s:=Finch.sheet) (u:=FinchPayload.plan) (c:=Braid.Frame.table)
      (of_spur (w:=Finch.mask) Finch.centers Finch.paths Finch.fits) Finch.layout
      Glaze.finch FinchPayload.valid)
    (by norm_num) read (by linarith only [hc]) hb h Finch.wins

#print axioms finch_of

theorem tern_of {r b : ℕ} {C : ℝ}
    (read : Point.Reading Braid.Frame.table C) (hc : 12 ≤ C)
    (hb : 9*(73440*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny r)) :
    Duo.Result Tern.small 50 46 (2*r+b) :=
  Ray.code (w:=Tern.mask) (s:=Tern.sheet) (e:=Tern.enc) (o:=TernPayload.board)
    (c:=Braid.Frame.table) (a:=73440) (C:=C) (b:=b) (r:=r)
    (Ray.glaze (w:=Tern.mask) (m:=31) (t:=10)
      (s:=Tern.sheet) (u:=TernPayload.plan) (c:=Braid.Frame.table)
      (of_tilt (w:=Tern.mask) Tern.centers Tern.paths Tern.fits) Tern.layout
      Glaze.tern TernPayload.valid)
    (by norm_num) read (by linarith only [hc]) hb h Tern.wins

#print axioms tern_of
end MIPStar.Connes.Phase3Wing.Ray.Games
