import Deprecated.Connes.Phase3Small.TiltCompareBase
import Deprecated.Connes.Phase3Small.SpurBound

/-! Declarations formerly in `Connes.Phase3Small.TiltCompare` that no main theorem uses. -/

/-! A conditional match can be completed when its opposite endpoint
also has a branch comparison with a regular representative of this row. -/
namespace MIPStar.Connes.Phase3Small.Tilt
open Square Matrix Mask
open Double (Test Letter bitA bitB cut)
open Duo (Site edge)
open Mux (Meter)

variable {w : Mask} (r : w.p.Centers)

instance (u : Site) (i : I) (v a p : Site) (b : I) :
    Decidable (matchOn (w:=w) r u i v a p b) := by
  unfold matchOn
  dsimp only
  infer_instance

noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {c : Test}
  {s : Aligned w.p c T δ} (t : Deep w s)

end
end MIPStar.Connes.Phase3Small.Tilt
