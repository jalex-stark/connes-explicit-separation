import Deprecated.Connes.Phase3Small.CanopyBase
import Deprecated.Connes.Phase3Small.BudTurn
import Deprecated.Connes.Phase3Small.MastLoss

/-! Declarations formerly in `Connes.Phase3Small.Canopy` that no main theorem uses. -/

/-! Combine reconstructed old columns, synthetic pins, and the
ordinary two-face rows. All slot and sign choices remain executable. -/
namespace MIPStar.Connes.Phase3Small.Canopy
open Square Weft Win
open Fern (Seed prices)
open Loft (Selected)
open Sprig (Job)
variable {n m l t : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers)
  (s : Relay l (m+t)) (u : Layout n l t) (c : Board n m)

variable (d : Design l m t) (Z : Fin t → Seed m t) (L : ℕ)

instance : Decidable (Ready (w:=w) τ r s u c d Z L) := by unfold Ready; infer_instance

end MIPStar.Connes.Phase3Small.Canopy
