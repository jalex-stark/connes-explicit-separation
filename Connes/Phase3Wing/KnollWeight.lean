import Connes.Phase3Small.LoftRead

/-! A moved row whose commutator dominates the direct rejection cost
admits a different Cauchy estimate for the same two measurement orders. -/
namespace MIPStar.Connes.Phase3Wing.Knoll
open Square Matrix AltPort Finset Weft Phase3Small Phase3Weft
open Win (sign)
open Drift (mask mask_true)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {P : Obs d}

theorem weighted (A B : Rect d k) :
    10*size A^2 ≤ 110*size B^2 + 11*size (A-B)^2 := by
  have c : Square.Close (size (A-B)) A B := le_rfl
  have v := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) c.bound 2
  linarith only [v,sq_nonneg (10*size B-size (A-B))]

theorem blend_le (P R : Obs d) (i j : J) (p q : Bool) (T : Rect d k) (V : M k) :
    20 * blend (part P i p) (part R j q) T V ≤
      120*size (part R j q * (part P i p*T*V))^2 + 11*size (comm P R i j T * V)^2 := by
  have h := weighted (part P i p * part R j q * T * V) (part R j q * part P i p * T * V)
  rw [← size_neg (_-_),neg_sub,Phase3Weft.separate] at h
  unfold blend
  rw [Matrix.mul_assoc (part R j q) (part P i p) T,
      Matrix.mul_assoc (part R j q) (part P i p*T) V] at h ⊢
  linarith only [h]

theorem cost_column {i j : J} (e : i ≠ j) (V : M k) (w : I → Bool)
    (same : ∀ a b, w a = false → w b = false → sign a i = sign b i)
    {z : ℝ} (hz : 0 ≤ z)
    (h : ∀ a, w a = false → size (part P i (sign a i)*T*V)^2 ≤ z)
    (R : Obs d) :
    20*(∑ a : I, if w a then 0 else blend (part P i (sign a i)) (part R j (sign a j)) T V)
      ≤ 120*z + 22*size (comm P R i j T * V)^2 := by
  by_cases bad : ∃ a, w a = false
  · obtain ⟨a,ha⟩ := bad
    let p := sign a i
    let X := part P i p*T*V
    let d0 := size (comm P R i j T * V)^2
    let f (q : Bool) := 120*size (part R j q * X)^2 + 11*d0
    have b : size X^2 ≤ z := h a ha
    rw [Finset.mul_sum]
    apply le_trans (b:=∑ z : I, if sign z i = p then f (sign z j) else 0)
    · apply sum_le_sum
      intro z _
      by_cases hz : w z = true
      · simp only [hz,if_true,mul_zero]
        split
        · unfold f d0
          positivity
        · exact le_rfl
      · have hp : sign z i = p := same z a (Bool.eq_false_iff.mpr hz) ha
        rw [if_neg hz,if_pos hp,hp]
        exact blend_le P R i j p _ _ _
    · rw [basket e]
      unfold f
      rw [sum_add_distrib,← Finset.mul_sum,part_total,sum_const,card_univ,
        Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
      unfold d0
      linarith only [b]
  · push Not at bad
    have htrue (a : I) : w a = true := by cases e : w a <;> simp_all
    simp only [htrue,if_true,sum_const_zero,mul_zero]
    positivity

theorem side {H K U : ℝ} {i j : J} {P R : Obs d} {Q : Obs k}
    (V : I → I → Bool) (e : i ≠ j)
    (hs : ∀ b a a', V a b = false → V a' b = false → sign a i = sign a' i)
    (hit : ∀ p, size (part P i p*T*Q.pick (mask V i p))^2 ≤ (H)^2)
    (bill : 240*H^2+22*K^2 ≤ 20*(U)^2)
    (w : size (comm P R i j T)^2 ≤ (K)^2) :
    (∑ a, ∑ b, if V a b then 0 else blend (part P i (sign a i)) (part R j (sign a j)) T (Q.P b)) ≤
      (U)^2 := by
  let X := comm P R i j T
  let A := fun p => part P i p*T*Q.pick (mask V i p)
  let Z := fun b => ∑ p, size (A p*Q.P b)^2
  have hz : (∑ b, Z b) ≤ 2*(H)^2 := by
    unfold Z
    rw [sum_comm]
    simp_rw [← Energy.cols]
    exact (sum_le_sum (s:=univ) fun p _ => hit p).trans (by simp)
  have col (b : I) :
      20*(∑ a, if V a b then 0 else blend (part P i (sign a i)) (part R j (sign a j)) T (Q.P b))
        ≤ 120*Z b + 22*size (X * Q.P b)^2 := by
    refine cost_column (P:=P) (T:=T) e (Q.P b) (fun a => V a b) (hs b)
      (sum_nonneg fun p _ => sq_nonneg _) ?_ R
    intro a ha
    refine le_trans ?_ (single_le_sum (f:=fun p => size (A p*Q.P b)^2)
      (fun _ _ => sq_nonneg _) (mem_univ (sign a i)))
    unfold A
    dsimp only
    rw [Matrix.mul_assoc _ (Q.pick _),Obs.pick,Q.at_right,mask_true V i ha]
    simp [bit]
  have total := sum_le_sum (s:=univ) fun b _ => col b
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Energy.cols Q X] at total
  change size X^2 ≤ _ at w
  rw [sum_comm]
  linarith only [total,hz,w,bill]

#print axioms side
end
end MIPStar.Connes.Phase3Wing.Knoll
