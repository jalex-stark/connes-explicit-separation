import Deprecated.Connes.Phase3Wing.KnollSelect
import Deprecated.Connes.Phase3Wing.KnollLoss

namespace MIPStar.Connes.Phase3Wing.Knoll.Pipit
open Phase3Small Square Weft Win
open Dock (Format Aim Tests)
open Harbor (matchCost hitCost cost)
open Loft (Used)
open Fern (prices Seed)
variable {d k n m l t : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers) (s : Relay l (m+t))
   (u : Layout n l t) (c : Board n m) (a : Aim l m t)

variable (Z : Fin t → Seed m t) (L : ℕ)
def Active : Prop :=
  (∀ x, Used u x → x ≠ a.spare ∧ (c.choices (u.origin x)).all (fun y =>
    decide (cost (w:=w) τ r s x (Fin.castAdd t y) ≤ 5*L)) = true) ∧
  (∀ i, i ≠ a.row → (u.moved i).first.index ≠ a.spare ∧ (u.moved i).last.index ≠ a.spare ∧
    Fern.Valid (w:=w) τ r s u c i (Z i) ∧
    Selected (w:=w) τ r s u c (prices Z) L i (u.moved i).first ∧
    Selected (w:=w) τ r s u c (prices Z) L i (u.moved i).last) ∧
  Tests (w:=w) τ r s u c a ∧ 359000 ≤ L

instance : Decidable (Active (w:=w) τ r s u c a Z L) := by unfold Active; infer_instance

end MIPStar.Connes.Phase3Wing.Knoll.Pipit
