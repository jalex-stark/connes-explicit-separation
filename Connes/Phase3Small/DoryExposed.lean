import Connes.Phase3Small.TillerDiag

/-! Under the D8 sign one can compare a whole masked shift, even
though there is no report on the other branch of that sign. -/
namespace MIPStar.Connes.Phase3Small.Dory
open Square Matrix Weft Finset AltPort
open Crew Oar
open Win (sign)
open Braid.Frame (table)
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k}

theorem tested (g c : J) (X : Obs d) (Q : Obs k) (v : Bits) (pos : 0 ≤ ε)
    (p : ∀ a b, sign a g = true → v b = true → sign a c ≠ sign b 1 →
        size (X.P a*T*Q.P b) ≤ ε) :
    Square.Close (8*ε) (part X g true*((X.row c).val*(T*Q.pick v)))
      (part X g true*((T*Q.pick v)*(Q.row 1).val)) := by
  let f := fun i => sign i g == true
  have test (a b : I) :
      size (X.P a * (part X g true*((X.row c).val*(T*Q.pick v)) -
        part X g true*((T*Q.pick v)*(Q.row 1).val)) * Q.P b) ≤ 2*ε := by
    change size (X.P a * (X.pick f*(X.eval (fun i => pm (sign i c))*(T*Q.pick v)) -
      X.pick f*((T*Q.pick v)*Q.eval (fun i => pm (sign i 1)))) * Q.P b) ≤ _
    rw [Matrix.mul_sub,Matrix.sub_mul]
    simp only [Matrix.mul_assoc,Obs.pick,Q.at_right,Matrix.mul_smul]
    simp only [← Matrix.mul_assoc,X.at_left,Matrix.smul_mul]
    have h : 0 ≤ 2*ε := by positivity
    by_cases i : sign a g = true
    · by_cases j : v b = true
      · by_cases t : sign a c = sign b 1
        · simp [f,i,j,t,bit,size,h]
        have m := p _ _ i j t
        simp only [f,i,j,bit,beq_self_eq_true,if_true,one_smul]
        have z (c : Bool) : size (pm c • (X.P a*T*Q.P b)) = size (X.P a*T*Q.P b) := by
          cases c <;> simp [pm,size_neg]
        apply le_trans (size_sub_le _ _)
        rw [z,z]
        linarith only [m]
      · simp [bit,j,size,h]
    · simp [f,bit,i,size,h]
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
  rw [Energy.blocks X Q]
  refine le_trans (sum_le_sum (g:=fun _ => ∑ _ : I, (2*ε)^2) fun i _ =>
    sum_le_sum fun j _ => pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (test i j) 2) ?_
  rw [sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
  exact le_of_eq (by push_cast; ring)

variable (s : Attempt (page first) T ε) (safe : Safe s)

include safe in
theorem complete {x : Fin 51} {y : Fin 31} {c : J} (p : y ∈ table.choices x)
    (bad : ∀ a b, sign a c ≠ sign b 1 → table.check x y a b = false) :
    Square.Close (8*ε)
      (part (s.P x) (axis first x) true*(((s.P x).row c).val*T))
      (part (s.P x) (axis first x) true*(T*(s.B y).val)) := by
  have w := tested (T:=T) (axis first x) c (s.P x) (s.Q y) (fun _ => true) s.pos
    (fun a b e _ t => safe _ _ p a b (bad a b t) (.inr e))
  rw [show (s.Q y).pick (fun _ => true) = 1 from (s.Q y).eval_one,Matrix.mul_one] at w
  exact w

theorem opposite (g c : J) (x : Fin 51) (p : ∀ a, (sign a g ^^ sign a c) = sign a 2)
    (Z : Rect d k) :
    part (s.P x) g true * (((s.P x).row c).val*Z) = -(part (s.P x) g true * (((s.P x).row 2).val*Z)) := by
  have r : part (s.P x) g true * ((s.P x).row c).val = -(part (s.P x) g true * ((s.P x).row 2).val) := by
    apply (s.P x).ext
    intro a
    change part (s.P x) g true * (s.P x).eval (fun i => pm (sign i c)) * (s.P x).P a =
      -(part (s.P x) g true * (s.P x).eval (fun i => pm (sign i 2))) * (s.P x).P a
    simp only [Matrix.mul_assoc,Matrix.neg_mul,part,Obs.pick,Obs.at_right,Matrix.mul_smul,
      ← p a,pm_xor]
    cases sign a g <;> cases sign a c <;> simp [pm,bit]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,r,Matrix.neg_mul]

theorem project (P : Obs d) (g : J) (X : Rect d k) :
    part P g true*X + part P g true*X = X - (P.row g).val*X := by
  rw [Crew.row_two,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,two_smul]
  abel

theorem twice {P : Obs d} {g : J} {X Y : Rect d k} {a : ℝ}
    (h : Square.Close a (part P g true*X) (part P g true*Y)) :
    Square.Close (a+a) (X-(P.row g).val*X) (Y-(P.row g).val*Y) := by
  rw [← project,← project]
  exact h.add h

#print axioms complete
#print axioms opposite
#print axioms twice
end
end MIPStar.Connes.Phase3Small.Dory
