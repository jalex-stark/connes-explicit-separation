import Deprecated.Connes.Phase3Small.FeatherCheckBase
import Deprecated.Connes.Phase3Small.FeatherPins

/-! Declarations formerly in `Connes.Phase3Small.FeatherCheck` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Small.Feather
open Square Matrix Weft
open Beam (Rates hit cost)
variable {d k n m l t : ℕ} {w : Mask} (r : w.p.Centers) (s : Relay l (m+t))
   (u : Layout n l t) (c : Board n m) (z : Fin t → Fin m × J) (L : ℕ)

instance (i : Fin t) (f : Face l) : Decidable (Selected (w:=w) r s u c z L i f) := by
  unfold Selected
  infer_instance

instance : Decidable (Ready (w:=w) r s u c z L) := by unfold Ready; infer_instance

variable {r s u c z L}

end MIPStar.Connes.Phase3Small.Feather
