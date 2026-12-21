import Deprecated.Connes.Phase3Small.DockCheckBase
import Deprecated.Connes.Phase3Small.DockMask

/-! Declarations formerly in `Connes.Phase3Small.DockCheck` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Small.Dock
open Square Weft Win
open Harbor (matchCost hitCost cost)
open Loft (Selected Used)
open Fern (prices Seed)
variable {d k n m l t : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers) (s : Relay l (m+t))
   (u : Layout n l t) (c : Board n m)

variable (a : Aim l m t)

instance : Decidable (Format u c a) := by
  unfold Format
  letI : DecidableEq (Face l) := fun i j => by
    cases i; cases j; simp [Face.mk.injEq]; infer_instance
  infer_instance

variable (Z : Fin t → Seed m t) (L : ℕ)
def Ready : Prop :=
  (∀ x, Used u x → x ≠ a.spare ∧ (c.choices (u.origin x)).all (fun y =>
    decide (cost (w:=w) τ r s x (Fin.castAdd t y) ≤ 5*L)) = true) ∧
  (∀ i, i ≠ a.row → (u.moved i).first.index ≠ a.spare ∧ (u.moved i).last.index ≠ a.spare ∧
    Fern.Valid (w:=w) τ r s u c i (Z i) ∧
    Selected (w:=w) τ r s u c (prices Z) L i (u.moved i).first ∧
    Selected (w:=w) τ r s u c (prices Z) L i (u.moved i).last) ∧
  Tests (w:=w) τ r s u c a ∧ Format u c a ∧ 580000 ≤ L

instance : Decidable (Ready (w:=w) τ r s u c a Z L) := by unfold Ready; infer_instance
end MIPStar.Connes.Phase3Small.Dock
