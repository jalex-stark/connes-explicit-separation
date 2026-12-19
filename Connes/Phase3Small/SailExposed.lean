import Connes.Phase3Small.SailCorners

/-! Under the D8 sign one can compare a whole masked shift, even
though there is no report on the other branch of that sign. -/
namespace MIPStar.Connes.Phase3Small.Sail
open Square Matrix Weft Finset AltPort
open Twig (page)
open Win (sign)
open Braid.Frame (table)
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k}

theorem tested (X : Obs d) (Q : Obs k) (v : Bits) (pos : 0 ≤ ε)
    (p : ∀ a b, sign a 0 = true → v b = true → sign a 2 ≠ sign b 1 →
        size (X.P a*T*Q.P b) ≤ ε) :
    Square.Close (8*ε) (part X 0 true*((X.row 2).val*(T*Q.pick v)))
      (part X 0 true*((T*Q.pick v)*(Q.row 1).val)) := by
  let f := fun i => sign i 0 == true
  have test (a b : I) :
      size (X.P a * (part X 0 true*((X.row 2).val*(T*Q.pick v)) -
        part X 0 true*((T*Q.pick v)*(Q.row 1).val)) * Q.P b) ≤ 2*ε := by
    change size (X.P a * (X.pick f*(X.eval (fun i => pm (sign i 2))*(T*Q.pick v)) -
      X.pick f*((T*Q.pick v)*Q.eval (fun i => pm (sign i 1)))) * Q.P b) ≤ _
    rw [Matrix.mul_sub,Matrix.sub_mul]
    simp only [Matrix.mul_assoc,Obs.pick,Q.at_right,Matrix.mul_smul]
    simp only [← Matrix.mul_assoc,X.at_left,Matrix.smul_mul]
    have h : 0 ≤ 2*ε := by positivity
    by_cases i : sign a 0 = true
    · by_cases j : v b = true
      · by_cases t : sign a 2 = sign b 1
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

variable (s : Attempt page T ε)

theorem branch (safe : Twig.Safe s) (y : Fin 31) (z : I) (h : y ∈ table.choices 33)
    {i j : I} (n : i ≠ j) (u : OnSide i j (page.color y) (Win.side (page.col y) z))
    (bad : ∀ a b, Win.side (page.col y) b = Win.side (page.col y) z → sign a 2 ≠ sign b 1 →
        table.check 33 y a b = false) :
    Square.Close (10*ε) (P s*((F s).val*(s.frame.atC i+s.frame.atC j)))
      (P s*((s.frame.atC i+s.frame.atC j)*(s.B y).val)) := by
  have j' := s.side_test y u
  rw [Obs.split_pair _ n,Matrix.add_mul] at j'
  have l := (j'.left (F s)).lproj (part_proj (s.P 33) 0 true)
  have r := (j'.right (s.B y)).lproj (part_proj (s.P 33) 0 true)
  have m := tested (T:=T) (s.P 33) (s.Q y)
    (Attempt.sideBit page y (Win.side (page.col y) z)) s.pos (by
      intro a b e t q
      exact safe _ _ h _ _ (bad a b (of_decide_eq_true t) q) (.inr e))
  exact ((l.trans m).trans r.symm).mono (by linarith)

theorem exposed (safe : Twig.Safe s) :
    Square.Close (10*ε) (P s*((F s).val*hi s)) (P s*(hi s*(s.B 25).val)) :=
  branch s safe 25 2 (by decide) (i:=1) (j:=3) (by decide) (by decide) (by decide)

theorem lower (safe : Twig.Safe s) :
    Square.Close (10*ε) (P s*((F s).val*lo s)) (P s*(lo s*(s.B 26).val)) :=
  branch s safe 26 0 (by decide) (i:=0) (j:=2) (by decide) (by decide) (by decide)

#print axioms tested
#print axioms exposed
#print axioms lower
end
end MIPStar.Connes.Phase3Small.Sail
