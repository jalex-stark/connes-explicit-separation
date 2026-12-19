import Connes.Phase3Small.DockMask

namespace MIPStar.Connes.Phase3Small.Dock
open Square Weft Win
open Harbor (matchCost hitCost cost)
open Loft (Selected Used)
open Fern (prices Seed)
variable {d k n m l t : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers) (s : Relay l (m+t))
   (u : Layout n l t) (c : Board n m)

structure Aim (l m t : ℕ) where
  row : Fin t
  main : Fin l
  spare : Fin l
  control : Fin l
  first : Fin m
  high : Fin m
  low : Fin m
  pos : Fin l
  neg : Fin l

def Gate (x : Fin l) (y : Fin m) (p : Bool) (n : ℕ) : Prop :=
  w.usable (s.p.x x) (s.p.y (Fin.castAdd t y)) ∧
  (∀ i j, s.board (u.board c) (s.p.x x) (s.p.y (Fin.castAdd t y)) i j = true →
    sign i 1 = true → sign j 0 = p → sign i 0 = sign j 1) ∧
  283*hitCost (w:=w) τ r (s.p.x x) (s.p.y (Fin.castAdd t y)) ≤ 2000*n

instance (x : Fin l) (y : Fin m) (p : Bool) (n : ℕ) :
    Decidable (Gate (w:=w) τ r s u c x y p n) := by unfold Gate; infer_instance

def Agree (x : Fin l) (y : Fin m) (i j : J) (n : ℕ) : Prop :=
  Feather.Same (w:=w) s u c x (Fin.castAdd t y) i j ∧
  matchCost (w:=w) τ r (s.p.x x) (s.p.y (Fin.castAdd t y)) ≤ 10*n

instance (x : Fin l) (y : Fin m) (i j : J) (n : ℕ) :
    Decidable (Agree (w:=w) τ r s u c x y i j n) := by unfold Agree; infer_instance

variable (a : Aim l m t)

def Tests : Prop :=
  Agree (w:=w) τ r s u c a.main a.first 1 1 19000 ∧
  Agree (w:=w) τ r s u c a.control a.high 0 0 5000 ∧
  Agree (w:=w) τ r s u c a.control a.low 0 0 10000 ∧
  Agree (w:=w) τ r s u c a.pos a.high 0 1 11000 ∧
  Agree (w:=w) τ r s u c a.neg a.low 0 1 12000 ∧
  Gate (w:=w) τ r s u c a.main a.high true 24000 ∧
  Gate (w:=w) τ r s u c a.main a.low false 29000

instance : Decidable (Tests (w:=w) τ r s u c a) := by unfold Tests; infer_instance

def Rule (y : Fin m) (V : I → I → Bool) : Prop :=
  (y = a.first ∧ Masked V 1 (fun _ => true)) ∨
  (y = a.high ∧ Masked V 0 (fun b => sign b 0 == true)) ∨
  (y = a.low ∧ Masked V 0 (fun b => sign b 0 == false))

instance (y : Fin m) (V : I → I → Bool) : Decidable (Rule a y V) := by unfold Rule; infer_instance

def Format : Prop :=
  a.main ≠ a.spare ∧
  (u.moved a.row).first = ⟨1,a.main⟩ ∧
  (u.moved a.row).last = ⟨0,a.spare⟩ ∧
  ∀ y ∈ c.choices (u.moved a.row).old, Rule a y (c.check (u.moved a.row).old y)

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
