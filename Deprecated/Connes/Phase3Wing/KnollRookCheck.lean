import Deprecated.Connes.Phase3Small.TackCostBase
import Deprecated.Connes.Phase3Wing.KnollSelect
import Deprecated.Connes.Phase3Wing.KnollLoss

namespace MIPStar.Connes.Phase3Wing.Knoll.Rook
open Phase3Small Square Weft Win
open Tack (Job Tested Correct Existing)
open Harbor (matchCost hitCost cost)
open Loft (Used)
open Fern (prices Seed)
open Dock (Aim)
variable {n m l t : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers) (s : Relay l (m+t))
   (u : Layout n l t) (c : Board n m)
variable (a : Aim l m t) (j : Job l m t) (Z : Fin t → Seed m t) (L : ℕ)

def Ready : Prop :=
  (∀ x, Used u x → x ≠ a.spare ∧ (c.choices (u.origin x)).all (fun y =>
    decide (¬ (x=j.witness ∧ y=j.column) → Existing (w:=w) τ r s u c L x y)) = true) ∧
  (∀ i, i ≠ a.row → (u.moved i).first.index ≠ a.spare ∧ (u.moved i).last.index ≠ a.spare ∧
    Fern.Valid (w:=w) τ r s u c i (Z i) ∧
    (i ≠ j.source → Selected (w:=w) τ r s u c (prices Z) L i (u.moved i).first) ∧
    Selected (w:=w) τ r s u c (prices Z) L i (u.moved i).last) ∧
  Dock.Tests (w:=w) τ r s u c a ∧ Tested (w:=w) τ r s u c j Z ∧ Correct u c a j ∧ 363000 ≤ L

instance : Decidable (Ready (w:=w) τ r s u c a j Z L) := by unfold Ready; infer_instance
end MIPStar.Connes.Phase3Wing.Knoll.Rook
