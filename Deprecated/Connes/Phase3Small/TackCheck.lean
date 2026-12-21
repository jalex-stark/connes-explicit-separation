import Deprecated.Connes.Phase3Small.TackCheckBase
import Deprecated.Connes.Phase3Small.DockRead

/-! Declarations formerly in `Connes.Phase3Small.TackCheck` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Small.Tack
open Square Weft Win
open Harbor (matchCost hitCost cost)
open Loft (Selected Used)
open Fern (prices Seed)
open Dock (Aim)
variable {n m l t : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers) (s : Relay l (m+t))
   (u : Layout n l t) (c : Board n m)
variable (a : Aim l m t) (j : Job l m t) (Z : Fin t → Seed m t) (L : ℕ)

instance : Decidable (Ready (w:=w) τ r s u c a j Z L) := by unfold Ready; infer_instance
end MIPStar.Connes.Phase3Small.Tack
