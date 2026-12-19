import Connes.EnergyPick

/-! FOCUS §1. A restricted comparison of two binary functions.
On a box, a gate sign only has to agree on one chosen side.
Sum the squared losing amplitudes before taking a square root. -/
namespace MIPStar.Connes.Square
open Matrix AltPort Finset Win
noncomputable section
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {P : Obs d} {Q : Obs k}
  {V : I → I → Bool} {z : J}

/-- The bit depends only on the specified sign. -/
def Depends (z : J) (b : Bits) := ∀ i j, sign i z = sign j z → b i = b j

def Test (T : Rect d k) (P : Obs d) (Q : Obs k) (V : I → I → Bool) (z : J) (δ : ℝ) :=
  ∀ b c mask : Bits, Depends z b →
    (∀ i j, V i j = true → mask j = true → b i = c j) →
    Close δ (P.pick b*T*Q.pick mask) (T*Q.pick c*Q.pick mask)

theorem restricted (h : Energy.Budget T P Q V δ) (e : 0 ≤ δ) (b c mask : Bits)
    (a : ∀ i j, V i j = true → mask j = true → b i = c j) :
    Close δ (P.pick b*T*Q.pick mask) (T*Q.pick c*Q.pick mask) := by
  unfold Close
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) e).mp
  rw [Energy.blocks P Q]
  apply le_trans _ h
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc (P.P i) _ (Q.P j),
    Matrix.mul_assoc _ (Q.pick mask),Matrix.mul_assoc (P.P i) _ (Q.P j),
    Matrix.mul_assoc _ (Q.pick mask),
    show Q.pick mask * Q.P j = bit (mask j) • Q.P j from Q.at_right _ _]
  cases v : mask j
  · simp only [bit,Bool.false_eq_true,if_false,zero_smul,Matrix.mul_zero,sub_self,size,
      rectHSNorm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    split <;> first | exact le_rfl | exact sq_nonneg _
  simp only [bit,if_true,one_smul]
  rw [← Matrix.mul_assoc (P.P i) _ (Q.P j),← Matrix.mul_assoc (P.P i),Obs.pick,P.at_left,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc _ (Q.pick c),Obs.pick,Q.at_right,
    Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc]
  split
  next g => simp only [a _ _ g v,sub_self,size,rectHSNorm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,le_refl]
  cases b i <;> cases c j <;> simp [bit,size_neg] <;> exact sq_nonneg _

theorem Obs.spin_bits (p : Obs d) (b : Bits) :
    (p.spin b).val = p.pick (fun i => !(b i)) + -p.pick b := by
  change p.eval (fun i => pm (b i)) = _
  apply p.ext
  intro i
  rw [add_mul,neg_mul,Obs.pick,Obs.pick,at_right,at_right,at_right]
  cases b i <;> simp [bit,pm]

theorem Test.spin (h : Test T P Q V z δ) (b c mask : Bits) (d : Depends z b)
    (a : ∀ i j, V i j = true → mask j = true → b i = c j) :
    Close (2*δ) (L (P.spin b) T*Q.pick mask) (R (Q.spin c) T*Q.pick mask) := by
  have m := h (fun i => !(b i)) (fun j => !(c j)) mask
    (fun i j u => congrArg (!·) (d i j u))
    (fun i j u v => congrArg (!·) (a i j u v))
  simp only [L,R,Obs.spin_bits,Matrix.add_mul,Matrix.mul_add,Matrix.neg_mul,Matrix.mul_neg,
    two_mul]
  exact m.add (h b c mask d a).neg

theorem Test.all (h : Test T P Q V z δ) (b c : Bits) (d : Depends z b)
    (a : ∀ i j, V i j = true → b i = c j) :
    Close δ (P.pick b*T) (T*Q.pick c) := by
  have w : Q.pick (fun _ => true) = 1 := Q.eval_one
  simpa only [w,Matrix.mul_one] using h b c (fun _ => true) d (fun i j u _ => a i j u)

theorem Test.signs (h : Test T P Q V z δ) (b c : Bits) (d : Depends z b)
    (a : ∀ i j, V i j = true → b i = c j) : Step (2*δ) T T (P.spin b) (Q.spin c) := by
  have w : Q.pick (fun _ => true) = 1 := Q.eval_one
  simpa only [w,Matrix.mul_one] using h.spin b c (fun _ => true) d (fun i j u _ => a i j u)

#print axioms restricted
#print axioms Test.signs
end
end MIPStar.Connes.Square
