import Connes.Phase3Gap.PilotTransport
import Connes.Phase3Gap.SunOffer
import Connes.Phase3Small.KiteSharpClosed
import Connes.Phase3Small.PloverSharpClosed
import Connes.Phase3Small.MurreClosed
import Connes.Phase3Small.AukClosed
import Connes.Phase3Small.FalconFern
import Connes.Phase3Small.HeronFern

namespace MIPStar.Connes.Phase3Gap.DPrice.BoardD
open Phase3Small Square Crown
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem sun_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 858000 ≤ 68400*C)
    (hb : 9*(68400*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result Double.First.small 61 58 (2*r+b) := by
  apply Double.result Double.First.wins
  change (Double.game Double.First.w old base 61 58).toGame.qValue ≤ _
  rw [← (Double.labels Double.First.w old base 61 58).q_eq,← same]
  exact Phase3Wing.Ray.exclude_frame (w:=mask) (s:=sheet) (o:=base) (c:=Braid.Frame.table) (a₀:=95000) (a:=68400)
    (C:=C) (b:=b) (r:=r) (sun (w:=mask) (s:=sheet) (o:=base)
      (c:=Braid.Frame.table) (a:=95000) centers paths priced
    (fun D ht => DPrice.Read.restore_axis D valid price Weft.Equal.valid ht))
    (by norm_num) _ _ read hc hb

#print axioms sun_at
end MIPStar.Connes.Phase3Gap.DPrice.BoardD

namespace MIPStar.Connes.Phase3Small.KiteSharp
open Kite
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
theorem sun_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 8 ≤ C)
    (hb : 9*(158400*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result small 49 49 (2*r+b) :=
  Phase3Wing.Ray.exclude_code (w:=mask) (s:=sheet) (e:=enc) (o:=KitePayload.board)
    (c:=Braid.Frame.table) (a₀:=220000) (a:=158400) (C:=C) (b:=b) (r:=r)
    (Beam.sun (w:=mask) (s:=sheet) (o:=KitePayload.board)
      (c:=Braid.Frame.table) (a:=220000) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(110000:ℕ) = 220000 by norm_num] using
      (Harbor.restore_axis (Harbor.steady D) layout checked KitePayload.valid ht)))
    (by norm_num) read (by linarith only [hc]) hb wins

#print axioms sun_at
end MIPStar.Connes.Phase3Small.KiteSharp

namespace MIPStar.Connes.Phase3Small.PloverSharp
open Plover
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
theorem sun_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 8 ≤ C)
    (hb : 9*(159840*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result small 49 48 (2*r+b) :=
  Phase3Wing.Ray.exclude_code (w:=mask) (s:=sheet) (e:=enc) (o:=PloverPayload.board)
    (c:=Braid.Frame.table) (a₀:=222000) (a:=159840) (C:=C) (b:=b) (r:=r)
    (Beam.sun (w:=mask) (s:=sheet) (o:=PloverPayload.board)
      (c:=Braid.Frame.table) (a:=222000) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(111000:ℕ) = 222000 by norm_num] using
      (Harbor.restore_axis (Harbor.steady D) layout checked PloverPayload.valid ht)))
    (by norm_num) read (by linarith only [hc]) hb wins

#print axioms sun_at
end MIPStar.Connes.Phase3Small.PloverSharp

namespace MIPStar.Connes.Phase3Small.Murre
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
theorem sun_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 8 ≤ C)
    (hb : 9*(156960*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result small 50 45 (2*r+b) :=
  Phase3Wing.Ray.exclude_code (w:=mask) (s:=sheet) (e:=enc) (o:=MurrePayload.board)
    (c:=Braid.Frame.table) (a₀:=218000) (a:=156960) (C:=C) (b:=b) (r:=r)
    (Phase3Wing.Ray.tilted_offer (w:=mask) (s:=sheet) (o:=MurrePayload.board)
      (c:=Braid.Frame.table) (a:=218000) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(109000:ℕ) = 218000 by norm_num] using
      (Harbor.restore_axis (Harbor.tilt D) layout checked MurrePayload.valid ht)))
    (by norm_num) read (by linarith only [hc]) hb wins

#print axioms sun_at
end MIPStar.Connes.Phase3Small.Murre

namespace MIPStar.Connes.Phase3Small.Auk
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
theorem sun_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 8 ≤ C)
    (hb : 9*(165600*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result small 48 48 (2*r+b) :=
  Phase3Wing.Ray.exclude_code (w:=mask) (s:=sheet) (e:=enc) (o:=AukPayload.board)
    (c:=Braid.Frame.table) (a₀:=230000) (a:=165600) (C:=C) (b:=b) (r:=r)
    (Beam.sun (w:=mask) (s:=sheet) (o:=AukPayload.board)
      (c:=Braid.Frame.table) (a:=230000) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(115000:ℕ) = 230000 by norm_num] using
      (Loft.restore_axis (Harbor.steady D) layout checked AukPayload.valid ht)))
    (by norm_num) read (by linarith only [hc]) hb wins

#print axioms sun_at
end MIPStar.Connes.Phase3Small.Auk

namespace MIPStar.Connes.Phase3Small.FalconFern
open Falcon
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
theorem sun_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 8 ≤ C)
    (hb : 9*(466560*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result small 47 46 (2*r+b) :=
  Phase3Wing.Ray.exclude_code (w:=mask) (s:=sheet) (e:=enc) (o:=FalconPayload.board)
    (c:=Braid.Frame.table) (a₀:=648000) (a:=466560) (C:=C) (b:=b) (r:=r)
    (Beam.sun (w:=mask) (s:=sheet) (o:=FalconPayload.board)
      (c:=Braid.Frame.table) (a:=648000) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(324000:ℕ) = 648000 by norm_num] using
      (Fern.restore_axis (Harbor.steady D) layout checked FalconPayload.valid ht)))
    (by norm_num) read (by linarith only [hc]) hb wins

#print axioms sun_at
end MIPStar.Connes.Phase3Small.FalconFern

namespace MIPStar.Connes.Phase3Small.HeronFern
open Heron
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
theorem sun_at {r b : ℕ} {C : ℝ}
    (read : Phase3Wing.Ray.Excludes Braid.Frame.table C r) (hc : 8 ≤ C)
    (hb : 9*(594720*C)^2 ≤ (2:ℝ)^b) :
    Duo.Result small 46 45 (2*r+b) :=
  Phase3Wing.Ray.exclude_code (w:=mask) (s:=sheet) (e:=enc) (o:=HeronPayload.board)
    (c:=Braid.Frame.table) (a₀:=826000) (a:=594720) (C:=C) (b:=b) (r:=r)
    (Phase3Wing.Ray.tilted_offer (w:=mask) (s:=sheet) (o:=HeronPayload.board)
      (c:=Braid.Frame.table) (a:=826000) centers paths fits
    (fun D ht => by simpa only [show (2:ℝ)*↑(413000:ℕ) = 826000 by norm_num] using
      (Fern.restore_axis (Harbor.tilt D) layout checked HeronPayload.valid ht)))
    (by norm_num) read (by linarith only [hc]) hb wins

#print axioms sun_at
end MIPStar.Connes.Phase3Small.HeronFern
