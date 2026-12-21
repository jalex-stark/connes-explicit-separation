import Deprecated.Connes.Phase3Obstruction.Rate

namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge Accel FiveSharp Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 580000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} [NeZero d] {X D : CMatrix d} {B : Base d} {ε L θ : ℝ}

theorem invoiceRate (u : Raw B D ε)
    (h : ∀ j : Track n, Rate D (track B j X) L)
    (g : ∀ j t, Rate D (probeAt B n 0 j t X) L) :
    (∑ j, slotPrice B n j X) ≤
      (n+1:ℝ)*(shearRate ε L + 6*lampRate ε L) + 2*tipRate ε L := by
  have l (j : Fin 3) : slotPrice B n (.inl j) X ≤
      (n+1:ℝ)*(if j = 0 then shearRate ε L else lampRate ε L) := by
    rw [slotLane]
    apply le_trans (b:=∑ _t : Fin (n+1), if j = 0 then shearRate ε L else lampRate ε L)
    · apply sum_le_sum
      intro t _
      rw [lanePrice]
      split
      · exact shearBound u (h (j,t))
      · exact lampBound u (h (j,t))
    · simp
  have m : (∑ j : Fin 4, slotPrice B n (.inr (.inl j)) X) ≤
      4*((n+1:ℝ)*lampRate ε L) := by
    apply le_trans (b:=∑ _j : Fin 4, ∑ _t : Fin (n+1), lampRate ε L)
    · apply sum_le_sum
      intro j _
      rw [slotMove]
      exact sum_le_sum fun t _ => lampBound u (g j t)
    · simp
  have t : (∑ j : Fin 2, slotPrice B n (.inr (.inr j)) X) ≤ 2*tipRate ε L := by
    apply le_trans (b:=∑ _j : Fin 2, tipRate ε L)
    · apply sum_le_sum
      intro j _
      rw [slotTip]
      exact tipBound u (h (0,tipTime n j))
    · simp
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have l₀ := l 0
  have l₁ := l 1
  have l₂ := l 2
  norm_num only [if_true,if_pos rfl,if_neg (by decide : (1 : Fin 3) ≠ 0),
    if_neg (by decide : (2 : Fin 3) ≠ 0)] at l₀ l₁ l₂
  rw [show (∑ j : Fin 3, slotPrice B n (.inl j) X) =
      slotPrice B n (.inl 0) X + (slotPrice B n (.inl 1) X + slotPrice B n (.inl 2) X) by
        simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]; rfl]
  linarith only [l₀,l₁,l₂,m,t]

def potUnits (n k : ℕ) : ℝ := (2*k+1:ℝ)*(720*(n:ℝ)+2)*4+4*14^2

def tunedCost (n k : ℕ) : ℝ := (k+1:ℝ) *
  ((n+1:ℝ)*(shearRate 2 (potUnits n k) + 6*lampRate 2 (potUnits n k)) +
    2*tipRate 2 (potUnits n k))

theorem unitRate (u : Raw B D (2*θ)) (hd : IsSelfAdjoint D) (hi : i ≤ k) (n : ℕ) :
    (∑ j, slotPrice B n j ((Weighted.block B n ^ i) (D^2))) ≤
      (n+1:ℝ)*(shearRate (2*θ) (potUnits n k * θ^2) + 6*lampRate (2*θ) (potUnits n k * θ^2)) +
        2*tipRate (2*θ) (potUnits n k * θ^2) := by
  have m := mul_le_mul_of_nonneg_left (u.bill_bound n)
    (show (0:ℝ) ≤ 2*k+1 by positivity)
  have p := bill_pos B D n
  apply invoiceRate u
  · intro j
    have a := (mixed_track B j).mul ((mixed_block B n).pow i)
    apply standardRate a hd
    rw [Module.End.mul_apply]
    unfold potUnits
    linarith only [pot_track B D ((Weighted.block B n ^ i) D) j,pot_blocks B D n i,m,
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) p,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) p,sq_nonneg θ]
  · intro j t
    have ht : disp (out B j) D ≤ 7*(2*θ) := by rw [out,disp_inv]; exact u.moveG _
    rw [probeAt,pow_zero,Module.End.mul_apply,Module.End.mul_apply,Module.End.one_apply]
    apply standardRate (mixed_probe B n i j t) hd
    unfold potUnits
    linarith only [pot_probe hi B D j t,m,pow_le_pow_left₀ (disp_pos _ _) ht 2]

theorem tunedBill (u : Raw B D (2*θ)) (hd : IsSelfAdjoint D) (n k : ℕ) :
    gross B n k (D^2) ≤ tunedCost n k * θ^2 := by
  rw [grossEq]
  apply (sum_le_sum (s:=univ) fun i (_ : i ∈ (univ : Finset (Fin (k+1)))) =>
    unitRate u hd (Nat.le_of_lt_succ i.isLt) n).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  unfold tunedCost lampRate shearRate tipRate
  ring

#print axioms tunedBill
end
end MIPStar.Connes.Phase3Obstruction
