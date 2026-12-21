import Connes.EnergyBlocks

/-! ENERGY §2. Transfer a binary event with coefficient one. The estimate
is valid for every common label of two answer maps. -/
namespace MIPStar.Connes.Energy

open Matrix Finset AltPort Square
noncomputable section

variable {d k n m w a : ℕ} {X Y : Type} {T : Rect d k} {P : Obs d} {Q : Obs k}
  {V : I → I → Bool} {ε : ℝ}

def Budget (T : Rect d k) (P : Obs d) (Q : Obs k) (V : I → I → Bool) (ε : ℝ) :=
  (∑ i, ∑ j, if V i j then 0 else size (P.P i*T*Q.P j)^2) ≤ ε^2

theorem projection (h : Budget T P Q V ε) (e : 0 ≤ ε) (b c : Bits)
    (a : ∀ i j, V i j = true → b i = c j) :
    Square.Close ε (P.pick b * T) (T * Q.pick c) := by
  unfold Square.Close
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) e).mp
  rw [blocks P Q]
  apply le_trans _ h
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc (P.P i),
    Obs.pick,P.at_left,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_assoc (P.P i) (T * Q.pick c) (Q.P j),Matrix.mul_assoc T (Q.pick c),
    Obs.pick,Q.at_right,Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc]
  split
  next g => simp only [a _ _ g,sub_self,size,rectHSNorm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,le_refl]
  cases b i <;> cases c j <;> simp [bit,size_neg] <;>
    exact sq_nonneg _

theorem miss (P : Obs d) (f g : Bits) (h : ∀ i, f i = true → g i ≠ true) :
    P.pick f * P.pick g = 0 := by
  rw [Obs.pick,Obs.pick,P.eval_mul]
  suffices e : ∀ i, bit (f i) * bit (g i) = 0 by simp [Obs.eval,e]
  intro i
  cases q : f i
  · simp [bit]
  · simp [bit,h i q]

#print axioms projection
end
end MIPStar.Connes.Energy
