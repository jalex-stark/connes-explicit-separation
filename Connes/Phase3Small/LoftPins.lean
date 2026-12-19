import Connes.Phase3Small.LoftTurn

namespace MIPStar.Connes.Phase3Small.Loft
open Square Matrix Weft
open Win (sign)
open Mux (Meter)
open Tide (slim slim_proj plain part_sign part_tag)
open Harbor (Rates alice bob matchCost hitCost)
open Phase3Weft (comm)

variable {d k n m l t : ℕ} {w : Mask} {τ : Bool} (r : w.p.Centers) (s : Relay l (m+t))
   (u : Layout n l t) (c : Board n m)

structure Origin (m t : ℕ) where
  first : Fin (m+t)
  firstAxis : J
  value : Bool
  last : Fin m
  lastAxis : J
  price : ℕ

abbrev Seed (m t : ℕ) := (Fin m × J) ⊕ Origin m t

def First (x : Fin l) (y : Fin (m+t)) (i j : J) (b : Bool) : Prop :=
  w.usable (s.p.x x) (s.p.y y) ∧
  ∀ a q, s.board (u.board c) (s.p.x x) (s.p.y y) a q = true →
    sign a i = decide (sign q j = b)

instance (x : Fin l) (y : Fin (m+t)) (i j : J) (b : Bool) :
    Decidable (First (w:=w) s u c x y i j b) := by unfold First; infer_instance

def Second (x : Fin l) (y : Fin (m+t)) (i j k : J) : Prop :=
  w.usable (s.p.x x) (s.p.y y) ∧
  ∀ a b, s.board (u.board c) (s.p.x x) (s.p.y y) a b = true →
    sign a i = true → sign a j = sign b k

instance (x : Fin l) (y : Fin (m+t)) (i j k : J) :
    Decidable (Second (w:=w) s u c x y i j k) := by unfold Second; infer_instance

noncomputable section
variable {r s u c} {T : Rect d k} {δ : ℝ}
  (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)

theorem first (x : Fin l) (y : Fin (m+t)) (i j : J) (p : Bool)
    (e : First (w:=w) s u c x y i j p) :
    Square.Close ((matchCost (w:=w) τ r (s.p.x x) (s.p.y y) : ℝ)/10*δ)
      ((slim (alice D x) i).P true*T) (T*(select (bob D y) j p).P true) := by
  let g := fun a => Tide.tag (decide (sign a j = p))
  have ep : (select (bob D y) j p).P true =
      ((D.b (s.p.y y)).post g).P (Tide.tag true) := by
    change (D.b (s.p.y y)).bunch (fun a => decide (sign a j = p)) true =
      (D.b (s.p.y y)).bunch g (Tide.tag true)
    apply Finset.sum_congr rfl
    intro a _
    simp only [g,Tide.tag]
    by_cases z : sign a j = p <;> simp [z]
  rw [slim_proj,ep]
  unfold alice
  rw [part_tag]
  refine D.agrees _ _ e.1 _ _ ?_ _
  intro a b h
  simp only [g,Tide.enc,Tide.tag,e.2 _ _ h]

theorem second (x : Fin l) (y : Fin (m+t)) (i j k : J)
    (e : Second (w:=w) s u c x y i j k) :
    Square.Close (283/200*((hitCost (w:=w) τ r (s.p.x x) (s.p.y y) : ℝ)/10*δ))
      ((slim (alice D x) j).P true*((slim (alice D x) i).P true*T))
      ((slim (alice D x) i).P true*T*(slim (bob D y) k).P true) := by
  have h := D.nonneg
  refine Phase3Gap.paired _ _ _ _ (by positivity) ?_ ?_
  all_goals
    simp only [slim_proj,Bool.not_true]
    unfold alice bob
    rw [part_sign,part_sign,part_sign,← Matrix.mul_assoc,Nine.both]
    apply D.hit _ _ e.1
    intro a b ha hb
    rw [Prod.mk.injEq] at ha
    apply Bool.eq_false_iff.mpr
    intro p
    have q := e.2 a b p ha.2
    simp [ha.1,hb] at q

#print axioms first
#print axioms second
end
end MIPStar.Connes.Phase3Small.Loft
