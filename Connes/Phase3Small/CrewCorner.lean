import Connes.Phase3Small.Crew
import Connes.Phase3Small.TiltHalf
import Connes.Weft.Part

/-! An exchange of corners with opposite signs gives an
anticommutator bound for the selected control. -/
namespace MIPStar.Connes.Phase3Small.Crew
open Square Matrix Weft
open Win (gray sign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε h : ℝ}
    {G : Gates} {s : Attempt (page G) T ε} {c : J} {x : Fin 51} {y : Fin 31} {i j : I}

abbrev control (s : Attempt (page G) T ε) (c : J) := s.frame.u 0 c

theorem acts (s : Attempt (page G) T ε) (c : J) (i : I) :
    (control s c).val * s.frame.atC i = pm (ch i c) • s.frame.atC i := by
  change ((s.frame.p 0).eval (fun a => pm (sign a c))) * ((s.frame.p 0).P (gray i)*T) =
    _ • ((s.frame.p 0).P (gray i)*T)
  rw [← Matrix.mul_assoc, Obs.at_right, Matrix.smul_mul]
  rfl

def Anti (C A : U d) (X : Rect d k) (a : ℝ) : Prop :=
  Square.Close a (A.val * (C.val * X)) (-(C.val * (A.val * X)))

theorem anti_step {A : U d} {B : U k}
    (p : Step h (s.frame.atC i) (s.frame.atC j) A B)
    (e : ch i c ≠ ch j c) :
    Anti (control s c) A (s.frame.atC i) (h+h) := by
  have a : pm (ch i c) = - pm (ch j c) := by
    cases t : ch i c <;> cases u : ch j c <;> simp [t,u,pm] at e ⊢
  change Square.Close h (A.val * s.frame.atC i) (s.frame.atC j * B.val) at p
  have q := (p.left (control s c)).neg
  rw [← Matrix.mul_assoc _ (s.frame.atC j),acts,Matrix.smul_mul,← neg_smul,← a] at q
  rw [Anti,acts,Matrix.mul_smul]
  exact (p.pm (ch i c)).trans q.symm

theorem paired {m : ℕ} (proof : s.Cross m y i j) (e : (page G).Edge x y i j false)
    (a : ch i c ≠ ch j c) :
    Anti (control s c) ((s.P x).row ((page G).color y)) (s.frame.atC i + s.frame.atC j)
      (4*(m:ℝ)*ε) := by
  have f := anti_step (s:=s) (proof x false e) a
  have g := anti_step (s:=s) (proof.flip x false e.flip) a.symm
  simp only [Anti,Attempt.edge,e.sum,e.flip.sum,Obs.shift_move,twist, Bool.false_eq_true,
    if_false] at f g
  have r := f.add g
  rw [Anti, Matrix.mul_add,Matrix.mul_add,Matrix.mul_add _ (s.frame.atC i),
      Matrix.mul_add, neg_add]
  exact r.mono (by linarith)

def Faces (i j l r : I) : Prop :=
  (i,j,l,r) = (0,1,2,3) ∨ (i,j,l,r) = (0,2,1,3) ∨ (i,j,l,r) = (0,3,1,2)

instance (i j l r : I) : Decidable (Faces i j l r) := by unfold Faces; infer_instance

theorem all_corners {l r : I} (s : Attempt (page G) T ε) (f : Faces i j l r) :
    s.frame.atC i + s.frame.atC j + (s.frame.atC l + s.frame.atC r) = T := by
  unfold Sharp.atC
  rw [← Matrix.add_mul,← Matrix.add_mul,← Matrix.add_mul]
  have v := (s.frame.p 0).Etotal
  rw [Fin.sum_univ_four] at v
  have w : (s.frame.p 0).E i + (s.frame.p 0).E j + ((s.frame.p 0).E l + (s.frame.p 0).E r) = 1 := by
    rw [← v]
    simp only [Faces,Prod.mk.injEq] at f
    rcases f with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> abel
  rw [w,Matrix.one_mul]

theorem both {m n : ℕ} {j' i' : I} {y' : Fin 31} {g : J}
    (a : s.Cross m y i j) (b : s.Cross n y' i' j')
    (e : (page G).Edge x y i j false) (f : (page G).Edge x y' i' j' false)
    (u : (page G).color y = g) (v : (page G).color y' = g)
    (a' : ch i c ≠ ch j c) (b' : ch i' c ≠ ch j' c) (w : Faces i j i' j') :
    Anti (control s c) ((s.P x).row g) T (4*((m:ℝ)+n)*ε) := by
  have p := paired a e a'
  have q := paired b f b'
  rw [u,Anti] at p
  rw [v,Anti] at q
  have h := p.add q
  rw [← Matrix.mul_add,← Matrix.mul_add,← neg_add,← Matrix.mul_add,← Matrix.mul_add,
    all_corners s w] at h
  exact h.mono (by linarith)

#print axioms paired
#print axioms both
end
end MIPStar.Connes.Phase3Small.Crew
