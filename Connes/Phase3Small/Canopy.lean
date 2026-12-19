import Connes.Phase3Small.BloomLoss
import Connes.Phase3Small.LeafPrice

/-! Combine reconstructed old columns, synthetic pins, and the
ordinary two-face rows. All slot and sign choices remain executable. -/
namespace MIPStar.Connes.Phase3Small.Canopy
open Square Weft Win
open Fern (Seed prices)
open Loft (Selected)
open Sprig (Job)
variable {n m l t : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers)
  (s : Relay l (m+t)) (u : Layout n l t) (c : Board n m)

structure Design (l m t : ℕ) where
  mast : J → Mast.Aim l m t
  spare : Fin l → Option J
  repair : Fin t → Option J
  leaf : Fin t
  path : Fern.Path m
  job : Fin 4 → Job l m t
  special : Fin m → Option (Fin 4)
  invert : Fin m → Bloom.Job l m t
  inverted : Fin m → Bool
  choose : Fin t → Fin (m+t) → Option (Fin (m+t))

variable (d : Design l m t) (Z : Fin t → Seed m t) (L : ℕ)

def via (i : Fin t) : Relay l (m+t) :=
  { s with p := { s.p with y := fun y => s.p.y ((d.choose i y).getD y) } }

def Ordinary (i : Fin t) : Prop :=
  d.spare (u.moved i).first.index = none ∧ d.spare (u.moved i).last.index = none ∧
  (if i = d.leaf then Leaf.Valid (w:=w) τ r (via s d i) u c i d.path (Z i)
   else Fern.Valid (w:=w) τ r (via s d i) u c i (Z i))

instance (i : Fin t) : Decidable (Ordinary (w:=w) τ r s u c d Z i) := by
  unfold Ordinary; infer_instance

def Row (i : Fin t) : Prop :=
  match d.repair i with
  | none => Ordinary (w:=w) τ r s u c d Z i
  | some z =>
    let a := d.mast z
    i = a.row ∧ d.spare a.main = none ∧ d.spare a.spare = some z ∧
    Mast.Tests (w:=w) τ r s u c a ∧ Mast.Format u c a

instance (i : Fin t) : Decidable (Row (w:=w) τ r s u c d Z i) := by
  unfold Row; cases d.repair i <;> dsimp only <;> infer_instance

def Plain (x : Fin l ⊕ Fin t) (y : Fin m) : Prop :=
  match x with
  | .inl q => Tack.Existing (w:=w) τ r s u c L q y
  | .inr i =>
      d.repair i ≠ none ∨
      ((via s d i).p.y (Fin.castAdd t y) = s.p.y (Fin.castAdd t y) ∧
       (c.color y = (u.moved i).first.axis →
        Selected (w:=w) τ r (via s d i) u c (prices Z) L i (u.moved i).first) ∧
       (c.color y = (u.moved i).last.axis →
        Selected (w:=w) τ r (via s d i) u c (prices Z) L i (u.moved i).last))

instance (x : Fin l ⊕ Fin t) (y : Fin m) : Decidable (Plain (w:=w) τ r s u c d Z L x y) := by
  cases x <;> unfold Plain <;> infer_instance

def Meets (j : Job l m t) (f : Face l) := f.index = j.witness ∧ f.axis = j.axis

instance (j : Job l m t) (f : Face l) : Decidable (Meets j f) := by unfold Meets; infer_instance

def Driven (j : Job l m t) (x : Fin l ⊕ Fin t) : Prop :=
  match x with
  | .inl q => q = j.witness
  | .inr i =>
    d.repair i = none ∧ Loft.charge (w:=w) τ r (via s d i) u i (prices Z i) ≤ (240000*2000)^2 ∧
    (Meets j (u.moved i).first ∨ Meets j (u.moved i).last)

instance (j : Job l m t) (x : Fin l ⊕ Fin t) : Decidable (Driven (w:=w) τ r s u d Z j x) := by
  cases x <;> unfold Driven <;> infer_instance

def Stays (j : Job l m t) (V : I → I → Bool) : Prop :=
  (∀ a b, sign b 0 ≠ j.active → V a b = true) ∨
    (∀ a b z, sign b 0 = sign z 0 → V a b = V a z)

instance (j : Job l m t) (V : I → I → Bool) : Decidable (Stays j V) := by unfold Stays; infer_instance

def Local (j : Job l m t) (x : Fin l ⊕ Fin t) (V : I → I → Bool) : Prop :=
  match x with
  | .inl q => Sprig.Direct (w:=w) τ r s u c j q V
  | .inr _ => False

instance (j : Job l m t) (x : Fin l ⊕ Fin t) (V : I → I → Bool) :
    Decidable (Local (w:=w) τ r s u c j x V) := by cases x <;> unfold Local <;> infer_instance

def Edge (x : Fin l ⊕ Fin t) (y : Fin m) : Prop :=
  if d.inverted y then
    let V := c.check (u.source x) y
    (x = .inl (d.invert y).witness ∧ Bloom.Test V (d.invert y).axis (d.invert y).side) ∨
      ((∀ a b v, sign b 1 = sign v 1 → V a b = V a v) ∧ Plain (w:=w) τ r s u c d Z L x y)
  else match d.special y with
  | none => Plain (w:=w) τ r s u c d Z L x y
  | some z =>
    let j := d.job z
    let V := c.check (u.source x) y
    (Sprig.Test V j.axis ∧ Driven (w:=w) τ r s u d Z j x) ∨
    (Stays j V ∧ ((j.sample = s.p.y (Fin.castAdd t y) ∧ Plain (w:=w) τ r s u c d Z L x y) ∨
         Local (w:=w) τ r s u c j x V))

instance (x : Fin l ⊕ Fin t) (y : Fin m) : Decidable (Edge (w:=w) τ r s u c d Z L x y) := by
  unfold Edge; split <;> cases d.special y <;> dsimp only <;> infer_instance

def Edges (x : Fin n) : Prop :=
  (c.choices x).all (fun y => decide (Edge (w:=w) τ r s u c d Z L (u.restore x) y)) = true

instance (x : Fin n) : Decidable (Edges (w:=w) τ r s u c d Z L x) := by unfold Edges; infer_instance

def Ready : Prop :=
  580000 ≤ L ∧
  (∀ q, Loft.Used u q → d.spare q = none) ∧
  (∀ i, Row (w:=w) τ r s u c d Z i) ∧
  (∀ z, Bud.Tested (w:=w) τ r s u c (d.job z)) ∧
  (∀ y, d.inverted y = true → (d.invert y).column = y ∧ Bloom.Tested (w:=w) τ r s u c (d.invert y)) ∧
  ∀ x, Edges (w:=w) τ r s u c d Z L x

instance : Decidable (Ready (w:=w) τ r s u c d Z L) := by unfold Ready; infer_instance

end MIPStar.Connes.Phase3Small.Canopy
