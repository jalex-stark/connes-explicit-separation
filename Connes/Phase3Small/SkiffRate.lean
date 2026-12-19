import Connes.Phase3Small.SkiffBill
import Connes.Phase3Small.CrewDirect
import Connes.Phase3Wing.KnollMastLoss

namespace MIPStar.Connes.Phase3Small.Skiff
open Square
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem point_support {n m l t d k : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Weft.Layout n l t} {c : Board n m}
    {T : Rect d k} {δ : ℝ}
    (D : Harbor.Rates (w:=w) τ r (s.board (u.board c)) T δ) :
    Canopy.Drives D 584000 := by
  intro a e z P f g y hy
  simpa only [Nat.cast_ofNat] using Phase3Wing.Knoll.Mast.special D a e z P f g y hy

theorem fine : Crew.Fine Deck.first (w:=mask) true centers sheet SkiffPayload.plan design 584000 := by
  decide +kernel

#print axioms fine
#print axioms point_support
end MIPStar.Connes.Phase3Small.Skiff
