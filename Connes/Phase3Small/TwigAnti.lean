import Connes.Phase3Small.TwigPaths
import Connes.Phase3Small.TiltHalf
import Connes.Weft.Part

/-! The third control acts with opposite signs at the ends
of every horizontal edge. -/
namespace MIPStar.Connes.Phase3Small.Twig
open Square Matrix Weft
open Win (gray sign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε h : ℝ}
    {s : Attempt page T ε} {x : Fin 51} {y : Fin 31} {i j : I}

abbrev control (s : Attempt page T ε) := s.frame.u 0 2

theorem acts (s : Attempt page T ε) (i : I) :
    (control s).val * s.frame.atC i = pm (ch i 2) • s.frame.atC i := by
  change ((s.frame.p 0).eval (fun a => pm (sign a 2))) * ((s.frame.p 0).P (gray i)*T) =
    _ • ((s.frame.p 0).P (gray i)*T)
  rw [← Matrix.mul_assoc, Obs.at_right, Matrix.smul_mul]
  rfl

def Anti (C A : U d) (X : Rect d k) (a : ℝ) : Prop :=
  Square.Close a (A.val * (C.val * X)) (-(C.val * (A.val * X)))

theorem anti_step {A : U d} {B : U k}
    (p : Step h (s.frame.atC i) (s.frame.atC j) A B)
    (e : ch i 2 ≠ ch j 2) :
    Anti (control s) A (s.frame.atC i) (h+h) := by
  have a : pm (ch i 2) = - pm (ch j 2) := by
    cases t : ch i 2 <;> cases u : ch j 2 <;> simp [t,u,pm] at e ⊢
  change Square.Close h (A.val * s.frame.atC i) (s.frame.atC j * B.val) at p
  have q := (p.left (control s)).neg
  rw [← Matrix.mul_assoc _ (s.frame.atC j),acts,Matrix.smul_mul,← neg_smul,← a] at q
  rw [Anti,acts,Matrix.mul_smul]
  exact (p.pm (ch i 2)).trans q.symm

theorem paired {m : ℕ} (c : s.Cross m y i j) (e : page.Edge x y i j false)
    (a : ch i 2 ≠ ch j 2) :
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

theorem both {m n : ℕ} (a : s.Cross m y 0 1) (b : s.Cross n y 2 3)
    (e : page.Edge x y 0 1 false) (f : page.Edge x y 2 3 false)
    (g : page.color y = 0) :
    Anti (control s) ((s.P x).row 0) T (4*((m:ℝ)+n)*ε) := by
  have r := paired a e (by decide)
  have t := paired b f (by decide)
  rw [g,Anti] at r t
  have h := r.add t
  have z : s.frame.atC 0 + s.frame.atC 1 + (s.frame.atC 2 + s.frame.atC 3) = T := by
    unfold Sharp.atC
    rw [← Matrix.add_mul,← Matrix.add_mul,← Matrix.add_mul]
    have v := (s.frame.p 0).Etotal
    rw [Fin.sum_univ_four] at v
    rw [show (s.frame.p 0).E 0 + (s.frame.p 0).E 1 + ((s.frame.p 0).E 2 + (s.frame.p 0).E 3)
         = 1 by rw [← v]; abel,Matrix.one_mul]
  rw [← Matrix.mul_add,← Matrix.mul_add,← neg_add,← Matrix.mul_add,← Matrix.mul_add,z] at h
  exact h.mono (by linarith)

theorem alert (s : Attempt page T ε) :
    Anti (control s) ((s.P 33).row 0) T (1600*ε) := by
  have h := both (c8_01 s) (c8_23 s) e33_01 e33_23 rfl
  norm_num at h
  exact h

#print axioms paired
#print axioms alert
end
end MIPStar.Connes.Phase3Small.Twig
