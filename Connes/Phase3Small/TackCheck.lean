import Connes.Phase3Small.TackTurn

namespace MIPStar.Connes.Phase3Small.Tack
open Square Weft Win
open Harbor (matchCost hitCost cost)
open Loft (Selected Used)
open Fern (prices Seed)
open Dock (Aim)
variable {n m l t : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers) (s : Relay l (m+t))
   (u : Layout n l t) (c : Board n m)
structure Job (l m t : ℕ) where
  column : Fin m
  source : Fin t
  witness : Fin l
  control : Double.Slot
variable (a : Aim l m t) (j : Job l m t) (Z : Fin t → Seed m t) (L : ℕ)

def Tested : Prop :=
  Fern.Link (w:=w) s u c j.control (s.p.y (Fin.castAdd t j.column)) 1 true false ∧
  Feather.Same (w:=w) s u c j.witness (Fin.natAdd m j.source) 1 1 ∧
  Ivy.Cut (w:=w) s u c j.witness j.column 1 false ∧
  matchCost (w:=w) τ r j.control (s.p.y (Fin.castAdd t j.column)) ≤ 112000 ∧
  matchCost (w:=w) τ r (s.p.x j.witness) (s.p.y (Fin.natAdd m j.source)) ≤ 99000 ∧
  283*Ivy.branch (w:=w) τ r s j.witness j.column ≤ 13000*2000 ∧
  Loft.charge (w:=w) τ r s u j.source (prices Z j.source) ≤ (53000*2000)^2

instance : Decidable (Tested (w:=w) τ r s u c j Z) := by unfold Tested; infer_instance

def Exception (x : Fin l ⊕ Fin t) : Prop :=
  x = .inl j.witness ∨ x = .inr j.source

instance (x : Fin l ⊕ Fin t) : Decidable (Exception j x) := by unfold Exception; infer_instance

def Special (x : Fin l ⊕ Fin t) (V : I → I → Bool) : Prop :=
  (Exception j x ∧ ∀ a b, V a b = false → sign a 1 = !sign b 1) ∨
  (¬ Exception j x ∧ ((∀ a b, sign b 0 = true → V a b = true) ∨
    (∀ a b z, sign b 0 = sign z 0 → V a b = V a z)))

instance (x : Fin l ⊕ Fin t) (V : I → I → Bool) : Decidable (Special j x V) := by
  unfold Special; infer_instance

def Correct : Prop :=
  a.row ≠ j.source ∧ (u.moved j.source).first.index = j.witness ∧
  (u.moved j.source).first.axis = 1 ∧
  (∀ y ∈ c.choices (u.moved j.source).old, c.color y = 1 → y = j.column) ∧
  ∀ x, j.column ∈ c.choices x → Special j (u.restore x) (c.check x j.column)

instance : Decidable (Correct u c a j) := by unfold Correct; infer_instance

def Existing (x : Fin l) (y : Fin m) : Prop :=
  s.covers w (u.board c) x (Fin.castAdd t y) ∧ cost (w:=w) τ r s x (Fin.castAdd t y) ≤ 5*L

instance (x : Fin l) (y : Fin m) : Decidable (Existing (w:=w) τ r s u c L x y) := by
  unfold Existing; infer_instance

def Ready : Prop :=
  (∀ x, Used u x → x ≠ a.spare ∧ (c.choices (u.origin x)).all (fun y =>
    decide (¬ (x=j.witness ∧ y=j.column) → Existing (w:=w) τ r s u c L x y)) = true) ∧
  (∀ i, i ≠ a.row → (u.moved i).first.index ≠ a.spare ∧ (u.moved i).last.index ≠ a.spare ∧
    Fern.Valid (w:=w) τ r s u c i (Z i) ∧
    (i ≠ j.source → Selected (w:=w) τ r s u c (prices Z) L i (u.moved i).first) ∧
    Selected (w:=w) τ r s u c (prices Z) L i (u.moved i).last) ∧
  Dock.Tests (w:=w) τ r s u c a ∧ Tested (w:=w) τ r s u c j Z ∧ Correct u c a j ∧ 580000 ≤ L

instance : Decidable (Ready (w:=w) τ r s u c a j Z L) := by unfold Ready; infer_instance
end MIPStar.Connes.Phase3Small.Tack
