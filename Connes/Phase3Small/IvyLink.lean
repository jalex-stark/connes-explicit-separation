import Connes.Phase3Small.IvyRound

/-! Two old columns use complementary values of the same control sign.
A shared third column ties their two copies of that control. -/
namespace MIPStar.Connes.Phase3Small.Ivy
open Square Matrix Weft
open Double (Slot)
open Mux (Meter)
open Win (sign)
open Tide (plain slim slim_proj part_tag part_sign)
open Harbor (Rates alice bob matchCost hitCost)
variable {n m l t d k : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers)
   (s : Relay l (m+t)) (u : Layout n l t) (c : Board n m)

def Link (x y : Slot) (i : J) : Prop := w.usable x y ∧
   ∀ a b, s.board (u.board c) x y a b = true → sign a i = sign b 0

def Cut (x : Fin l) (y : Fin m) (i : J) (p : Bool) : Prop :=
  w.usable (s.p.x x) (s.p.y (Fin.castAdd t y)) ∧
  ∀ a b, s.board (u.board c) (s.p.x x) (s.p.y (Fin.castAdd t y)) a b = true →
    sign b 0 = p → sign a i = sign b 1

instance (x : Fin l) (y : Fin m) (i : J) (p : Bool) : Decidable (Cut (w:=w) s u c x y i p) := by
  unfold Cut; infer_instance

def branch (x : Fin l) (y : Fin m) :=
  hitCost (w:=w) τ r (s.p.x x) (s.p.y (Fin.castAdd t y))

noncomputable section
variable {s u c r τ} {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)

theorem cut (x : Fin l) (y : Fin m) (i : J) (p : Bool) (e : Cut (w:=w) s u c x y i p) :
    let Y := bob D (Fin.castAdd t y)
    Square.Close (283/200*((branch (w:=w) τ r s x y : ℝ)/10*δ))
      ((slim (alice D x) i).P true*(T*part Y 0 p)) (T*part Y 0 p*part Y 1 true) := by
  have h := D.nonneg
  dsimp only
  rw [← slim_proj (bob D _) 1]
  refine Phase3Gap.paired _ _ _ _ (by positivity) ?_ ?_
  all_goals
    simp only [slim_proj,Bool.not_true]
    unfold alice bob
    rw [part_sign,part_sign,part_sign,← Matrix.mul_assoc,Matrix.mul_assoc _ _
      ((Meter.post _ _).P _),Nine.both]
    apply D.hit _ _ e.1
    intro a b ha hb
    rw [Prod.mk.injEq] at hb
    apply Bool.eq_false_iff.mpr
    intro t'
    have q := e.2 a b t' hb.1
    simp [ha,hb.2] at q

#print axioms cut
end
end MIPStar.Connes.Phase3Small.Ivy
