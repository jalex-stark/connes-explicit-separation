import Connes.Phase3Small.SailCorners
import Connes.Phase3Small.TiltHalf
import Connes.Weft.Part

/-! The first control acts with opposite signs at the ends
of every vertical and diagonal edge. -/
namespace MIPStar.Connes.Phase3Small.Sail
open Square Matrix Weft
open Twig (page)
open Birch (trimmed)
open Win (gray sign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε h : ℝ}
    {s : Attempt page T ε} {x : Fin 51} {y : Fin 31} {i j : I}

abbrev control (s : Attempt page T ε) := s.frame.u 0 0

theorem acts (s : Attempt page T ε) (i : I) :
    (control s).val * s.frame.atC i = pm (ch i 0) • s.frame.atC i := by
  change ((s.frame.p 0).eval (fun a => pm (sign a 0))) * ((s.frame.p 0).P (gray i)*T) =
    _ • ((s.frame.p 0).P (gray i)*T)
  rw [← Matrix.mul_assoc, Obs.at_right, Matrix.smul_mul]
  rfl

def Anti (C A : U d) (X : Rect d k) (a : ℝ) : Prop :=
  Square.Close a (A.val * (C.val * X)) (-(C.val * (A.val * X)))

theorem anti_step {A : U d} {B : U k}
    (p : Step h (s.frame.atC i) (s.frame.atC j) A B)
    (e : ch i 0 ≠ ch j 0) :
    Anti (control s) A (s.frame.atC i) (h+h) := by
  have a : pm (ch i 0) = - pm (ch j 0) := by
    cases t : ch i 0 <;> cases u : ch j 0 <;> simp [t,u,pm] at e ⊢
  change Square.Close h (A.val * s.frame.atC i) (s.frame.atC j * B.val) at p
  have q := (p.left (control s)).neg
  rw [← Matrix.mul_assoc _ (s.frame.atC j),acts,Matrix.smul_mul,← neg_smul,← a] at q
  rw [Anti,acts,Matrix.mul_smul]
  exact (p.pm (ch i 0)).trans q.symm

theorem paired {m : ℕ} (c : s.Cross m y i j) (e : page.Edge x y i j false)
    (a : ch i 0 ≠ ch j 0) :
    Anti (control s) ((s.P x).row (page.color y)) (s.frame.atC i + s.frame.atC j)
      (4*(m:ℝ)*ε) := by
  have f := anti_step (s:=s) (c x false e) a
  have g := anti_step (s:=s) (c.flip x false e.flip) a.symm
  simp only [Anti,Attempt.edge,e.sum,e.flip.sum,Obs.shift_move,twist, Bool.false_eq_true,
    if_false] at f g
  have r := f.add g
  rw [Anti, Matrix.mul_add,Matrix.mul_add,Matrix.mul_add _ (s.frame.atC i),
      Matrix.mul_add, neg_add]
  exact r.mono (by linarith)

theorem both {m n : ℕ} (a : s.Cross m y 0 3) (b : s.Cross n y 1 2)
    (e : page.Edge x y 0 3 false) (f : page.Edge x y 1 2 false)
    (g : page.color y = 1) :
    Anti (control s) ((s.P x).row 1) T (4*((m:ℝ)+n)*ε) := by
  have r := paired a e (by decide)
  have t := paired b f (by decide)
  rw [g,Anti] at r t
  have h := r.add t
  have z : s.frame.atC 0 + s.frame.atC 3 + (s.frame.atC 1 + s.frame.atC 2) = T := by
    unfold Sharp.atC
    rw [← Matrix.add_mul,← Matrix.add_mul,← Matrix.add_mul]
    have v := (s.frame.p 0).Etotal
    rw [Fin.sum_univ_four] at v
    rw [show (s.frame.p 0).E 0 + (s.frame.p 0).E 3 + ((s.frame.p 0).E 1 + (s.frame.p 0).E 2)
         = 1 by rw [← v]; abel,Matrix.one_mul]
  rw [← Matrix.mul_add,← Matrix.mul_add,← neg_add,← Matrix.mul_add,← Matrix.mul_add,z] at h
  exact h.mono (by linarith)

def price (x : Fin 51) : ℝ := if x = 34 then 92 else 318

theorem alert (s : Attempt page T ε) (x : Fin 51) (e : trimmed x = true) :
    Anti (control s) ((s.P x).row 1) T (2*price x*ε) := by
  have u : x = 43 ∨ x = 34 := by simpa [trimmed] using e
  rcases u with rfl|rfl
  · have h := both (c18_03 s) (c18_12 s) e43_03 e43_12 rfl
    norm_num [price,show (43:Fin 51) ≠ 34 by decide] at h ⊢
    exact h
  · have h := both (c15_03 s) (c15_12 s) e34_03 e34_12 rfl
    norm_num [price] at h ⊢
    exact h

theorem alert8 (s : Attempt page T ε) :
    Twig.Anti (Twig.control s) ((s.P 33).row 0) T (276*ε) := by
  have h := Twig.both (c8_01 s) (c8_23 s) e33_01 e33_23 rfl
  norm_num at h
  exact h

theorem anti_path (s : Attempt page T ε) :
    Anti (control s) (path s) (hi s) (368*ε) := by
  have a := anti_step (s:=s) (out s) (by decide)
  have b := anti_step (s:=s) (back s) (by decide)
  unfold Anti at a b
  have r := a.add b
  rw [Anti,hi,Matrix.mul_add, Matrix.mul_add, Matrix.mul_add _ (s.frame.atC 1),
      Matrix.mul_add, neg_add]
  exact r.mono (by linarith)

#print axioms alert8
#print axioms anti_path
#print axioms paired
#print axioms alert
end
end MIPStar.Connes.Phase3Small.Sail
