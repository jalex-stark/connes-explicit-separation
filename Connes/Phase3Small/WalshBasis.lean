import Connes.Phase3Small.Staging

namespace MIPStar.Connes.Phase3Small.Walsh
open Square Matrix
open Win (sign gray)
noncomputable section
variable {d k : ℕ}

def reflect (p : Obs d) (j : J) := p.spin (fun i => decide (i=gray (move j)))

theorem reflect_val (p : Obs d) (j : J) :
    (reflect p j).val = 1 - (2:ℂ) • p.E (move j) := by
  apply p.ext
  intro i
  unfold reflect Obs.E
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Obs.spin,Obs.at_right]
  by_cases h : i = gray (move j)
  · rw [h,p.ok.idem,decide_eq_true rfl]
    simp only [pm,if_true,neg_smul,one_smul,two_smul]
    abel
  · rw [p.ok.orth _ _ (Ne.symm h),decide_eq_false h]
    simp [pm]

def mix (p : Obs d) (a : I) (j : J) :=
  p.spin (fun i => if i=a then false else !(sign a j ^^ sign i j))

theorem mix_val (p : Obs d) (a : I) (j : J) :
    (mix p a j).val = (2:ℂ) • p.P a - pm (sign a j) • (p.row j).val := by
  apply p.ext
  intro i
  unfold mix Obs.row Obs.spin
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Obs.at_right,Obs.at_right,smul_smul]
  dsimp only
  by_cases h : i = a
  · rw [h,p.ok.idem,pm_sq,if_pos rfl]
    simp only [pm,Bool.false_eq_true,if_false,one_smul,two_smul]
    abel
  · rw [p.ok.orth _ _ (Ne.symm h),if_neg h,← pm_xor]
    cases sign a j ^^ sign i j <;> simp [pm]

theorem algebra (P : M d) (T X Y Z S A B C : Rect d k)
    (eq : T+T = S+X+Y+Z) (e : P*S = 0)
    (a : P*A=A) (b : P*B=0) (c : P*C=0) :
    (1-(2:ℂ) • P)*(T-X) - T =
      -((X-A) - P*(X-A) + P*((Y-B)+(Z-C))) := by
  have h := congrArg (fun V : Rect d k => P*V) eq
  simp only [Matrix.mul_add,e,zero_add] at h
  simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul,Matrix.mul_sub,
    Matrix.mul_add,a,b,c,two_smul,sub_zero]
  rw [h]
  abel

#print axioms algebra
end
end MIPStar.Connes.Phase3Small.Walsh
