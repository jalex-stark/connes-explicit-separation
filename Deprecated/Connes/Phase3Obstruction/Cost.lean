import Deprecated.Connes.Phase3Obstruction.Fund

/-!
Prices of the nine observations, following Accel/Cost and HingeFee.
The separate charges use six lamp paths, one shear path, and two
point evaluations. No additional tests are needed along each path.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge Accel FiveSharp Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 250000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} [NeZero d] {X D : CMatrix d} {B : Base d} {e a b : ℝ}

def bounded (B : Base d) (X : CMatrix d) (b : ℝ) :=
  ∀ j : Weighted.Slot, probe (tests B j) X ≤ b

theorem plain (u : Tested B D e) (hd : IsSelfAdjoint D) (hi : i ≤ k) (w : Track n) :
    bounded B (track B w ((Weighted.block B n ^ i) (D^2)))
      (2*e^2 + 8*((2*k+1:ℝ)*bill B D n + 4*a^2)) := by
  intro s
  have v := point_cost u hd (n:=n) (k:=k) (⟨i,by omega⟩,w,s)
  rw [checkPrice_eq] at v
  apply v.trans
  linarith only [sq_nonneg a,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (bill_pos B D n)]

theorem translated (u : Tested B D e) (hd : IsSelfAdjoint D)
    (ha : ∀ j, disp (B.G j) D ≤ a) (hi : i ≤ k) (j : Fin 4) (t : Fin (n+1)) :
    bounded B (probeAt B n 0 j t ((Weighted.block B n ^ i) (D^2)))
      (2*e^2 + 8*((2*k+1:ℝ)*bill B D n + 4*a^2)) := by
  intro s
  let z := tests B s
  have h : WeightedNear D e z.1 z.2 := tested_iff.mp u s
  have m : price z.1 z.2 (D^2) ≤ e^2 := by
    rw [price_sq _ _ hd]
    exact pow_le_pow_left₀ (hsNorm_nonneg _) h _
  have a0 : disp (out B j) D ≤ a := by rw [out,disp_inv]; exact ha _
  have w := (mixed_probe B n i j t).price_le hd z.1 z.2
  rw [probeAt,pow_zero,Module.End.mul_apply,Module.End.mul_apply,Module.End.one_apply]
  apply w.trans
  linarith only [pot_probe hi B D j t,m,pow_le_pow_left₀ (disp_pos _ _) a0 2]

theorem billCoeffs
    (h : ∀ j : Track n, bounded B (track B j X) b)
    (g : ∀ j t, bounded B (probeAt B n 0 j t X) b) :
    (∑ j, slotPrice B n j X) ≤ ((n+1:ℝ)*(1/2 + 6*(35/128)) + 2*(84/64))*b := by
  have l (j : Fin 3) : slotPrice B n (.inl j) X ≤
      (n+1:ℝ)*((if j = 0 then (1/2:ℝ) else 35/128)*b) := by
    rw [slotLane]
    apply le_trans (b:=∑ _t : Fin (n+1), ((if j = 0 then (1/2:ℝ) else 35/128)*b))
    · apply sum_le_sum
      intro t _
      rw [lanePrice]
      split
      · exact mul_le_mul_of_nonneg_left (toll_le B.shears
          (fun s => h (j,t) (.inl s))) (by norm_num : (0:ℝ) ≤ 1/2)
      · exact lampCheap B (fun s => h (j,t) (.inr (.inl s)))
    · simp
  have m : (∑ j : Fin 4, slotPrice B n (.inr (.inl j)) X) ≤
      4*((n+1:ℝ)*(35/128*b)) := by
    apply le_trans (b:=∑ _j : Fin 4, ∑ _t : Fin (n+1), 35/128*b)
    · apply sum_le_sum
      intro j _
      rw [slotMove]
      exact sum_le_sum fun t _ => lampCheap B (fun s => g j t (.inr (.inl s)))
    · simp
  have t : (∑ j : Fin 2, slotPrice B n (.inr (.inr j)) X) ≤ 2*(84/64*b) := by
    apply le_trans (b:=∑ _j : Fin 2, 84/64*b)
    · apply sum_le_sum
      intro j _
      rw [slotTip]
      have v := extras_le B (X:=track B (0,tipTime n j) X) (b:=b)
        (fun s => h (0,tipTime n j) (.inr (.inr s)))
      linarith only [v]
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

def fair (n k : ℕ) : ℝ :=
  (k+1:ℝ) * ((n+1:ℝ)*(1/2 + 6*(35/128)) + 2*(84/64)) *
    (2*(1524000*2)^2 + 8*((2*k+1:ℝ)*(720*(n:ℝ)+2)*4+4*14^2))

theorem fairBill {θ : ℝ} (u : Raw B D (2*θ)) (hd : IsSelfAdjoint D) (n k : ℕ) :
    gross B n k (D^2) ≤ fair n k * θ^2 := by
  let b := 2*(1524000*(2*θ))^2 + 8*((2*k+1:ℝ)*bill B D n + 4*(7*(2*θ))^2)
  let v := ((n+1:ℝ)*(1/2 + 6*(35/128)) + 2*(84/64))
  have l : gross B n k (D^2) ≤ ∑ _i : Fin (k+1), v*b := by
    rw [grossEq]
    apply sum_le_sum
    intro i _
    have h := Carry.tested u
    have hi := Nat.le_of_lt_succ i.isLt
    exact billCoeffs (fun j => plain h hd hi j) (translated h hd u.moveG hi)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at l
  apply l.trans
  have m := mul_le_mul_of_nonneg_left (u.bill_bound n)
    (show (0:ℝ) ≤ (k+1:ℝ)*v*8*(2*k+1:ℝ) by unfold v; positivity)
  unfold fair b v
  unfold v at m
  linarith only [m]

#print axioms fairBill
end
end MIPStar.Connes.Phase3Obstruction
