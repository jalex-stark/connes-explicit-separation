import Connes.Phase3Small.SprigLoss

namespace MIPStar.Connes.Phase3Small.Sprig
open Square Matrix Weft
open Win (sign)
open Double (Slot)
open Harbor (Rates alice bob hitCost matchCost)
open Tide (plain slim slim_proj part_sign)
open Mux (Meter)
variable {n m l t d k : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers)
  (s : Relay l (m+t)) (u : Layout n l t) (c : Board n m)

structure Job (l m t : ℕ) where
  column : Fin m
  sample : Slot
  replacement : Fin (m+t)
  witness : Fin l
  axis : J
  control : Slot
  root : J
  level : Bool
  active : Bool

def Cut (x : Fin l) (y : Slot) (i : J) (p : Bool) : Prop :=
  w.usable (s.p.x x) y ∧
  ∀ a b, s.board (u.board c) (s.p.x x) y a b = true → sign b 0 = p → sign a i = sign b 1

instance (x : Fin l) (y : Slot) (i : J) (p : Bool) :
    Decidable (Cut (w:=w) s u c x y i p) := by unfold Cut; infer_instance

variable (j : Job l m t)

def Tested : Prop :=
  Fern.Link (w:=w) s u c j.control j.sample j.root j.level j.active ∧
  Feather.Same (w:=w) s u c j.witness j.replacement j.axis 1 ∧
  Cut (w:=w) s u c j.witness j.sample j.axis j.active ∧
  matchCost (w:=w) τ r j.control j.sample ≤ 130000 ∧
  matchCost (w:=w) τ r (s.p.x j.witness) (s.p.y j.replacement) ≤ 170000 ∧
  283*hitCost (w:=w) τ r (s.p.x j.witness) j.sample ≤ 13000*2000

instance : Decidable (Tested (w:=w) τ r s u c j) := by unfold Tested; infer_instance

def Direct (x : Fin l) (V : I → I → Bool) : Prop :=
  w.usable (s.p.x x) j.sample ∧ hitCost (w:=w) τ r (s.p.x x) j.sample ≤ 1000000 ∧
  ∀ a b, s.board (u.board c) (s.p.x x) j.sample a b = true → V a b = true

instance (x : Fin l) (V : I → I → Bool) : Decidable (Direct (w:=w) τ r s u c j x V) := by
  unfold Direct; infer_instance

noncomputable section
variable {τ r s u c j} {T : Rect d k} {δ : ℝ}
  (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)

theorem cut (x : Fin l) (y : Slot) (i : J) (p : Bool) (e : Cut (w:=w) s u c x y i p) :
    let Y := plain (D.b y)
    Square.Close (283/200*((hitCost (w:=w) τ r (s.p.x x) y : ℝ)/10*δ))
      ((slim (alice D x) i).P true*(T*part Y 0 p)) (T*part Y 0 p*part Y 1 true) := by
  have h := D.nonneg
  dsimp only
  rw [← slim_proj (plain (D.b y)) 1]
  refine Phase3Gap.paired _ _ _ _ (by positivity) ?_ ?_
  all_goals
    simp only [slim_proj,Bool.not_true]
    unfold alice
    rw [part_sign,part_sign,part_sign,← Matrix.mul_assoc,Matrix.mul_assoc _ _
      ((Meter.post _ _).P _),Nine.both]
    apply D.hit _ _ e.1
    intro a b ha hb
    rw [Prod.mk.injEq] at hb
    apply Bool.eq_false_iff.mpr
    intro t'
    have q := e.2 a b t' hb.1
    simp [ha,hb.2] at q

theorem pass (z : Tested (w:=w) τ r s u c j) :
    Signal (alice D j.witness) j.axis (plain (D.b j.sample)) (bob D j.replacement) j.active T δ := by
  obtain ⟨f,g,h,k,l,y⟩ := z
  have A : (matchCost (w:=w) τ r j.control j.sample : ℝ) ≤ 130000 := by exact_mod_cast k
  have B : (matchCost (w:=w) τ r (s.p.x j.witness) (s.p.y j.replacement) : ℝ) ≤ 170000 := by
    exact_mod_cast l
  have C : 283*(hitCost (w:=w) τ r (s.p.x j.witness) j.sample : ℝ) ≤ 13000*2000 :=
    by exact_mod_cast y
  refine signal (plain (D.a j.control)) _ _ _ j.root _ j.level _ D.nonneg ?_ ?_ ?_
  · exact (Fern.link D _ _ _ _ _ f).mono (by linarith only [mul_le_mul_of_nonneg_right A D.nonneg])
  · exact (Harbor.same D _ _ _ _ g).mono (by linarith only [mul_le_mul_of_nonneg_right B D.nonneg])
  · have p := cut D _ _ _ _ h
    simp only [slim_proj] at p
    exact p.mono (by linarith only [mul_le_mul_of_nonneg_right C D.nonneg])

#print axioms pass
end
end MIPStar.Connes.Phase3Small.Sprig
