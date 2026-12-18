module

public import Connes.Prism.Polynomial
public import Connes.Cross.Facts

@[expose] public section
/-! Transfer the polynomial identity between mirrors of binary projections. -/
namespace MIPStar.Connes.Prism

open Matrix ThomGame.Analysis Square Trit MIPStar.Connes.Cross
noncomputable section
variable {d k w : ℕ} {P R : M d} {A B : M k} {a δ : ℝ} {T : Rect d k}

theorem weight_split (p : IsStarProjection P) (r : IsStarProjection R) :
    weight (P+R) = (P+R-(P*R+R*P))+(P+R-(P*R+R*P)) := by
  simp only [weight,mul_add,add_mul,p.isIdempotentElem.eq,r.isIdempotentElem.eq]
  abel

theorem weight_transfer (p : IsStarProjection P) (r : IsStarProjection R)
    (s : IsStarProjection A) (b : IsStarProjection B)
    (h : Square.Close δ (P*T) (T*A)) (g : Square.Close δ (R*T) (T*B)) :
    Square.Close (12*δ) (weight (P+R)*T) (T*weight (A+B)) := by
  have k := (active_product p b g h).add (active_product r s h g)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.add_mul,Matrix.mul_assoc,
    Matrix.mul_assoc,← Matrix.mul_add] at k
  have v := h.add g
  rw [← Matrix.add_mul,← Matrix.mul_add] at v
  have z := factor (Cross.reverse v k)
  rw [← Matrix.sub_mul,← Matrix.mul_sub,← Matrix.add_mul,← Matrix.mul_add,
    show 2*(δ+δ+(δ+δ+(δ+δ))) = 12*δ by ring] at z
  rw [weight_split p r,weight_split s b]
  exact z

theorem weight_anti (p : IsStarProjection P) (r : IsStarProjection R) (n : 0 ≤ a)
    (h : Slide T a (sign p) (sign r) true) :
    Square.Close a (weight (P+R)*T) T := by
  rw [Slide,AtVec,twist,ite_eq_left rfl,L_neg,L_mul,L_mul,sign_L,sign_L,sign_L,sign_L,
    Square.Close] at h
  have y : size (weight (P+R)*T-T + (weight (P+R)*T-T)) ≤ a := by
    rw [← size_neg]
    convert h using 2
    simp only [weight_split p r,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
      Matrix.mul_assoc]
    abel
  rw [Clip.twice] at y
  exact show size (weight (P+R)*T-T) ≤ a by linarith

theorem slide_bits {x y : U d} (b c : Bool) (h : Slide T a x y true) :
    Slide T a (twist b x) (twist c y) true := by
  rw [Slide] at h ⊢
  rw [← twist_mul,← mul_twist,← twist_mul,← mul_twist]
  cases b <;> cases c
  · exact h
  · exact h.neg
  · exact h.neg
  · exact h.neg.neg

variable {Q : Clip.Bits w k} {g : Registers T Q δ}

theorem anti_flip {i j : Fin w} (u v : K)
    (h : Slide T a (g.u (i,0)) (g.u (j,0)) true) :
    Slide T a (g.u (i,u)) (g.u (j,v)) true := by
  have e (i : Fin w) (u : K) : g.u (i,u) = twist (u == 1) (g.u (i,0)) := by
    fin_cases u
    · rfl
    · exact g.flipped (i,0)
  rw [e i u,e j v]
  exact slide_bits _ _ h

theorem anti_on_right (p q : Clip.Pin w) (n : 0 ≤ a)
    (h : Slide T a (g.u (p.1,0)) (g.u (q.1,0)) true) :
    Square.Close (480*δ+a) (T*weight (Clip.read Q p+Clip.read Q q)) T := by
  have t := weight_transfer (g.left_proj p) (g.left_proj q) (Clip.proj Q p)
    (Clip.proj Q q) (g.agree p) (g.agree q)
  have v := weight_anti (g.left_proj p) (g.left_proj q) n (anti_flip p.2 q.2 h)
  exact (t.symm.trans v).mono (by linarith)

#print axioms anti_on_right
end
end MIPStar.Connes.Prism
