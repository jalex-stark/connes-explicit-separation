import Connes.Phase3Gap.PilotTransport
import Connes.Phase3Wing.RayOffer
import Connes.Phase3Wing.GlazeCert
import Connes.Phase3Wing.KnollPipitRead
import Connes.Phase3Wing.KnollPipitCert
import Connes.Phase3Wing.KnollRookRead
import Connes.Phase3Wing.KnollRookCert
import Connes.Phase3Small.KestrelPointRate
import Connes.Phase3Small.MerlinPointRate
import Connes.Phase3Small.TwigOffer
import Connes.Phase3Small.CygnetPointRate

namespace MIPStar.Connes.Phase3Wing.Ray.Games
open Phase3Small Phase3Gap Crown Glaze
set_option maxHeartbeats 500000
set_option maxRecDepth 32768

theorem quill_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 12 ≤ C)
    (hb : 9*(73440*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result Quill.small 50 50 (2*r+b) :=
  Ray.exclude_code (w:=Quill.mask) (s:=Quill.sheet) (e:=Quill.enc) (o:=QuillPayload.board)
    (c:=Braid.Frame.table) (a:=73440) (C:=C) (b:=b) (r:=r)
    (Ray.glaze (w:=Quill.mask) (m:=31) (t:=11)
      (s:=Quill.sheet) (u:=QuillPayload.plan) (c:=Braid.Frame.table)
      (of_standard (w:=Quill.mask) Quill.centers Quill.paths Quill.beamProfile) Quill.layout
      Glaze.quill QuillPayload.valid)
    (by norm_num) read (by linarith only [hc]) hb Quill.wins

#print axioms quill_at

theorem lark_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 12 ≤ C)
    (hb : 9*(73440*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result Lark.small 50 51 (2*r+b) :=
  Ray.exclude_code (w:=Lark.mask) (s:=Lark.sheet) (e:=Lark.enc) (o:=LarkPayload.board)
    (c:=Braid.Frame.table) (a:=73440) (C:=C) (b:=b) (r:=r)
    (Ray.glaze (w:=Lark.mask) (m:=31) (t:=11)
      (s:=Lark.sheet) (u:=LarkPayload.plan) (c:=Braid.Frame.table)
      (of_standard (w:=Lark.mask) Lark.centers Lark.paths Lark.beamProfile) Lark.layout
      Glaze.lark LarkPayload.valid)
    (by norm_num) read (by linarith only [hc]) hb Lark.wins

#print axioms lark_at

theorem gull_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 12 ≤ C)
    (hb : 9*(73440*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result Gull.small 50 49 (2*r+b) :=
  Ray.exclude_code (w:=Gull.mask) (s:=Gull.sheet) (e:=Gull.enc) (o:=GullPayload.board)
    (c:=Braid.Frame.table) (a:=73440) (C:=C) (b:=b) (r:=r)
    (Ray.glaze (w:=Gull.mask) (m:=31) (t:=11)
      (s:=Gull.sheet) (u:=GullPayload.plan) (c:=Braid.Frame.table)
      (of_spur (w:=Gull.mask) Gull.centers Gull.paths Gull.fits) Gull.layout
      Glaze.gull GullPayload.valid)
    (by norm_num) read (by linarith only [hc]) hb Gull.wins

#print axioms gull_at

theorem wren_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 12 ≤ C)
    (hb : 9*(73440*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result Wren.small 50 48 (2*r+b) :=
  Ray.exclude_code (w:=Wren.mask) (s:=Wren.sheet) (e:=Wren.enc) (o:=WrenPayload.board)
    (c:=Braid.Frame.table) (a:=73440) (C:=C) (b:=b) (r:=r)
    (Ray.glaze (w:=Wren.mask) (m:=31) (t:=11)
      (s:=Wren.sheet) (u:=WrenPayload.plan) (c:=Braid.Frame.table)
      (of_spur (w:=Wren.mask) Wren.centers Wren.paths Wren.fits) Wren.layout
      Glaze.wren WrenPayload.valid)
    (by norm_num) read (by linarith only [hc]) hb Wren.wins

#print axioms wren_at

theorem finch_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 12 ≤ C)
    (hb : 9*(73440*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result Finch.small 50 47 (2*r+b) :=
  Ray.exclude_code (w:=Finch.mask) (s:=Finch.sheet) (e:=Finch.enc) (o:=FinchPayload.board)
    (c:=Braid.Frame.table) (a:=73440) (C:=C) (b:=b) (r:=r)
    (Ray.glaze (w:=Finch.mask) (m:=31) (t:=10)
      (s:=Finch.sheet) (u:=FinchPayload.plan) (c:=Braid.Frame.table)
      (of_spur (w:=Finch.mask) Finch.centers Finch.paths Finch.fits) Finch.layout
      Glaze.finch FinchPayload.valid)
    (by norm_num) read (by linarith only [hc]) hb Finch.wins

#print axioms finch_at

theorem tern_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 12 ≤ C)
    (hb : 9*(73440*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result Tern.small 50 46 (2*r+b) :=
  Ray.exclude_code (w:=Tern.mask) (s:=Tern.sheet) (e:=Tern.enc) (o:=TernPayload.board)
    (c:=Braid.Frame.table) (a:=73440) (C:=C) (b:=b) (r:=r)
    (Ray.glaze (w:=Tern.mask) (m:=31) (t:=10)
      (s:=Tern.sheet) (u:=TernPayload.plan) (c:=Braid.Frame.table)
      (of_tilt (w:=Tern.mask) Tern.centers Tern.paths Tern.fits) Tern.layout
      Glaze.tern TernPayload.valid)
    (by norm_num) read (by linarith only [hc]) hb Tern.wins

#print axioms tern_at
end MIPStar.Connes.Phase3Wing.Ray.Games

namespace MIPStar.Connes.Phase3Wing.Ray.Pipit
open Phase3Small Phase3Small.Pipit
open Knoll.Pipit
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
theorem point_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 2 ≤ C)
    (hb : 9*(552960*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result small 45 45 (2*r+b) :=
  Ray.exclude_code (w:=mask) (s:=sheet) (e:=enc) (o:=PipitPayload.board)
    (c:=Braid.Frame.table) (a:=552960) (C:=C) (b:=b) (r:=r)
    (Ray.tilted_offer (w:=mask) (s:=sheet) (o:=PipitPayload.board)
      (c:=Braid.Frame.table) (a:=768000) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(384000:ℕ) = 768000 by norm_num] using
      (Knoll.Pipit.restore_axis (Harbor.tilt D) format layout checked PipitPayload.valid ht)))
    (by norm_num) read (by linarith only [hc]) hb wins

#print axioms point_at
end MIPStar.Connes.Phase3Wing.Ray.Pipit

namespace MIPStar.Connes.Phase3Wing.Ray.Rook
open Phase3Small Phase3Small.Rook
open Knoll.Rook
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
theorem point_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 2 ≤ C)
    (hb : 9*(552960*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result small 45 44 (2*r+b) :=
  Ray.exclude_code (w:=mask) (s:=sheet) (e:=enc) (o:=RookPayload.board)
    (c:=Braid.Frame.table) (a:=552960) (C:=C) (b:=b) (r:=r)
    (Ray.tilted_offer (w:=mask) (s:=sheet) (o:=RookPayload.board)
      (c:=Braid.Frame.table) (a:=768000) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(384000:ℕ) = 768000 by norm_num] using
      (Knoll.Rook.restore_axis (Harbor.tilt D) format checked RookPayload.valid ht)))
    (by norm_num) read (by linarith only [hc]) hb wins

#print axioms point_at
end MIPStar.Connes.Phase3Wing.Ray.Rook

namespace MIPStar.Connes.Phase3Wing.Ray.Kestrel
open Phase3Small Phase3Small.Kestrel
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768
theorem point_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 8 ≤ C)
    (hb : 9*(840960*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result small 44 44 (2*r+b) :=
  Ray.exclude_code (w:=mask) (s:=sheet) (e:=enc) (o:=KestrelPayload.board)
    (c:=Braid.Frame.table) (a:=840960) (C:=C) (b:=b) (r:=r)
    (Ray.tilted_offer (w:=mask) (s:=sheet) (o:=KestrelPayload.board)
      (c:=Braid.Frame.table) (a:=1168000) centers paths fits
      (fun D ht => by
        simpa only [show (2:ℝ)*↑(584000:ℕ) = 1168000 by norm_num] using
          (Stem.restore_axis (Harbor.tilt D) (point_support _) point_checked KestrelPayload.valid ht)))
    (by norm_num) read (by linarith only [hc]) hb wins

#print axioms point_checked
#print axioms point_at
end MIPStar.Connes.Phase3Wing.Ray.Kestrel

namespace MIPStar.Connes.Phase3Wing.Ray.Merlin
open Phase3Small Phase3Small.Merlin
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768
theorem point_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 8 ≤ C)
    (hb : 9*(840960*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result small 44 43 (2*r+b) :=
  Ray.exclude_code (w:=mask) (s:=sheet) (e:=enc) (o:=KestrelPayload.board)
    (c:=Braid.Frame.table) (a:=840960) (C:=C) (b:=b) (r:=r)
    (Ray.tilted_offer (w:=mask) (s:=sheet) (o:=KestrelPayload.board)
      (c:=Braid.Frame.table) (a:=1168000) centers paths fits
      (fun D ht => by
        simpa only [show (2:ℝ)*↑(584000:ℕ) = 1168000 by norm_num] using
          (Canopy.restore_axis (Harbor.tilt D) (point_support _) checked KestrelPayload.valid ht)))
    (by norm_num) read (by linarith only [hc]) hb wins

#print axioms point_at
end MIPStar.Connes.Phase3Wing.Ray.Merlin

namespace MIPStar.Connes.Phase3Wing.Ray.Cygnet
open Phase3Small Phase3Small.Cygnet
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768
theorem point_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 8 ≤ C)
    (hb : 9*(233564705095680*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result small 43 43 (2*r+b) :=
  Ray.exclude_code (w:=mask) (s:=sheet) (e:=enc) (o:=CygnetPayload.board)
    (c:=Braid.Frame.table) (a:=233564705095680) (C:=C) (b:=b) (r:=r)
    (Ray.tilted_offer (w:=mask) (s:=sheet) (o:=CygnetPayload.board)
      (c:=Braid.Frame.table) (a:=324395423744000) centers paths fits
      (fun D ht => by
        simpa only [show ∀ γ : ℝ, 43288*(6416*(2*↑(584000:ℕ)*γ)) = 324395423744000*γ by
          intro γ; push_cast; ring] using
          (Twig.offer (Harbor.tilt D) (point_support _) checked CygnetPayload.clipped fine ht)))
    (by norm_num) read (by linarith only [hc]) hb wins

#print axioms point_at
end MIPStar.Connes.Phase3Wing.Ray.Cygnet
