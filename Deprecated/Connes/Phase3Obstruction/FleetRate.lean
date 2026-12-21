import Deprecated.Connes.Phase3Obstruction.Fleet
import Deprecated.Connes.Phase3Obstruction.TunedCost

/-! Evaluate the weighted charge using the estimates in Rate and TunedCost. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge Accel FiveSharp Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 580000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} [NeZero d] {X D : CMatrix d} {B : Base d} {ε L θ : ℝ}

theorem fleetInvoice (u : Raw B D ε)
    (h : ∀ j : Track n, Rate D (track B j X) L)
    (g : ∀ j t, Rate D (probeAt B n 0 j t X) L) :
    (∑ j, factor j * slotPrice B n j X) ≤
      (n+1:ℝ)*(1/36*shearRate ε L + (1/64+1+4/9)*lampRate ε L) + 257*tipRate ε L := by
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
  have t (j : Fin 2) : slotPrice B n (.inr (.inr j)) X ≤ tipRate ε L := by
    rw [slotTip]
    exact tipBound u (h (0,tipTime n j))
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have l₀ := l 0
  have l₁ := l 1
  have l₂ := l 2
  norm_num only [if_true,if_pos rfl,if_neg (by decide : (1 : Fin 3) ≠ 0),
    if_neg (by decide : (2 : Fin 3) ≠ 0)] at l₀ l₁ l₂
  have m₁ : ∑ j : Fin 4, factor (.inr (.inl j)) * slotPrice B n (.inr (.inl j)) X =
      1/9 * ∑ j : Fin 4, slotPrice B n (.inr (.inl j)) X := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => rfl
  have s₂ (f : Fin 2 → ℝ) : ∑ j, f j = f 0 + f 1 := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]; rfl
  have s₃ (f : Fin 3 → ℝ) : ∑ j, f j = f 0 + (f 1 + f 2) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]; rfl
  rw [m₁,s₂,s₃]
  norm_num only [factor,if_true,if_pos rfl,if_neg (by decide : (1:Fin 3) ≠ 0),
    if_neg (by decide : (2:Fin 3) ≠ 0),if_neg (by decide : (2:Fin 3) ≠ 1),
    if_neg (by decide : (1:Fin 2) ≠ 0)]
  linarith only [l₀,l₁,l₂,m,t 0,t 1]

def fleetCost (n k : ℕ) : ℝ := (k+1:ℝ) *
  ((n+1:ℝ)*(1/36*shearRate 2 (potUnits n k) + (1/64+1+4/9)*lampRate 2 (potUnits n k)) +
    257*tipRate 2 (potUnits n k))

theorem fleetUnit (u : Raw B D (2*θ)) (hd : IsSelfAdjoint D) (hi : i ≤ k) (n : ℕ) :
    (∑ j, factor j * slotPrice B n j ((Weighted.block B n ^ i) (D^2))) ≤
      (n+1:ℝ)*(1/36*shearRate (2*θ) (potUnits n k * θ^2) + (1/64+1+4/9)*lampRate (2*θ) (potUnits n k * θ^2)) +
        257*tipRate (2*θ) (potUnits n k * θ^2) := by
  have m := mul_le_mul_of_nonneg_left (u.bill_bound n)
    (show (0:ℝ) ≤ 2*k+1 by positivity)
  have p := bill_pos B D n
  apply fleetInvoice u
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

theorem fleetBill (u : Raw B D (2*θ)) (hd : IsSelfAdjoint D) (n k : ℕ) :
    cargo B n k (D^2) ≤ fleetCost n k * θ^2 := by
  rw [cargoEq]
  apply (sum_le_sum (s:=univ) fun i (_ : i ∈ (univ : Finset (Fin (k+1)))) =>
    fleetUnit u hd (Nat.le_of_lt_succ i.isLt) n).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  unfold fleetCost lampRate shearRate tipRate
  ring

#print axioms fleetBill
end
end MIPStar.Connes.Phase3Obstruction
