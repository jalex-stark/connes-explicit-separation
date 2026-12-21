import Deprecated.Connes.Phase3Small.MastBase

namespace MIPStar.Connes.Phase3Small.Mast
open Square Weft Win
open Harbor (matchCost hitCost)
open Dock (Masked Agree)
variable {n m l t : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers) (s : Relay l (m+t))
   (u : Layout n l t) (c : Board n m)

structure Aim (l m t : ℕ) where
  row : Fin t
  main : Fin l
  spare : Fin l
  first : Fin m
  high : Fin m
  low : Fin m
  pos : Fin l
  neg : Fin l
  primary : J
  aux : J
  ctrl : Double.Slot
  on : Bool

def Gate (x : Fin l) (y : Fin m) (i j : J) (p : Bool) (z : ℕ) : Prop :=
  w.usable (s.p.x x) (s.p.y (Fin.castAdd t y)) ∧
  (∀ a b, s.board (u.board c) (s.p.x x) (s.p.y (Fin.castAdd t y)) a b = true →
    sign a i = true → sign b 0 = p → sign a j = sign b 1) ∧
  283*hitCost (w:=w) τ r (s.p.x x) (s.p.y (Fin.castAdd t y)) ≤ 2000*z

instance (x : Fin l) (y : Fin m) (i j : J) (p : Bool) (z : ℕ) :
    Decidable (Gate (w:=w) τ r s u c x y i j p z) := by unfold Gate; infer_instance

def Link (x : Double.Slot) (y : Fin m) (i : J) (b p : Bool) (z : ℕ) : Prop :=
  Fern.Link (w:=w) s u c x (s.p.y (Fin.castAdd t y)) i b p ∧
  matchCost (w:=w) τ r x (s.p.y (Fin.castAdd t y)) ≤ 10*z

instance (x : Double.Slot) (y : Fin m) (i : J) (b p : Bool) (z : ℕ) :
    Decidable (Link (w:=w) τ r s u c x y i b p z) := by unfold Link; infer_instance

def Cut (x : Fin l) (y : Fin m) (j : J) (p : Bool) (z : ℕ) : Prop :=
  Ivy.Cut (w:=w) s u c x y j p ∧ 283*Ivy.branch (w:=w) τ r s x y ≤ 2000*z

instance (x : Fin l) (y : Fin m) (j : J) (p : Bool) (z : ℕ) :
    Decidable (Cut (w:=w) τ r s u c x y j p z) := by unfold Cut; infer_instance

variable (a : Aim l m t)

def Tests : Prop :=
  Agree (w:=w) τ r s u c a.main a.first a.primary 1 19000 ∧
  Link (w:=w) τ r s u c a.ctrl a.high a.aux a.on true 12000 ∧
  Link (w:=w) τ r s u c a.ctrl a.low a.aux (!a.on) false 16000 ∧
  Cut (w:=w) τ r s u c a.pos a.high a.aux true 25000 ∧
  Cut (w:=w) τ r s u c a.neg a.low a.aux false 24000 ∧
  Gate (w:=w) τ r s u c a.main a.high a.primary a.aux true 24000 ∧
  Gate (w:=w) τ r s u c a.main a.low a.primary a.aux false 29000

instance : Decidable (Tests (w:=w) τ r s u c a) := by unfold Tests; infer_instance

def Rule (y : Fin m) (V : I → I → Bool) : Prop :=
  (y = a.first ∧ Masked V a.primary (fun _ => true)) ∨
  (y = a.high ∧ Masked V a.aux (fun b => sign b 0 == true)) ∨
  (y = a.low ∧ Masked V a.aux (fun b => sign b 0 == false))

instance (y : Fin m) (V : I → I → Bool) : Decidable (Rule a y V) := by unfold Rule; infer_instance

def Format : Prop :=
  a.primary ≠ a.aux ∧
  (u.moved a.row).first.axis = a.primary ∧ (u.moved a.row).first.index = a.main ∧
  (u.moved a.row).last.axis = a.aux ∧ (u.moved a.row).last.index = a.spare ∧
  ∀ y ∈ c.choices (u.moved a.row).old, Rule a y (c.check (u.moved a.row).old y)

instance : Decidable (Format u c a) := by unfold Format; infer_instance

end MIPStar.Connes.Phase3Small.Mast
