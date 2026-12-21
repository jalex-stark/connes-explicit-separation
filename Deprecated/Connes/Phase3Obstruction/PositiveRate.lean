import Deprecated.Connes.Phase3Obstruction.PositiveSchedule

/-! Evaluate the new panel and shear prices as in CentralRate. -/
namespace MIPStar.Connes.Phase3Obstruction.Positive
open Central.Exchange (Combo combo)
open Central (axisTest centerTest axes corners)
open AltPort Crown Weighted Hinge Accel FiveSharp Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 580000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} [NeZero d] {X D : CMatrix d} {B : Base d} {ε L θ : ℝ}

def rateLamp (ε L : ℝ) :=
  1/262144 * ((7*(9/4*ε^2*524000000000+144*L) + 3*(8*(140000*ε)^2+32*L)) +
    2*5*(2*(300*ε)^2+8*L) + 31*3*(2*(340*ε)^2+8*L))

omit [NeZero d] in
theorem boundLamp (u : Raw B D ε) (r : Combo D X L) : lampCost B X ≤ rateLamp ε L := by
  obtain ⟨cd,ce,de⟩ := flatPairs u
  have a (i : Fin 5) : axisTest B i X ≤ 2*(300*ε)^2+8*L := r.1 (u.orders i)
  have b := flatPanel u r.1 2 3 cd
  have c := flatPanel u r.1 2 4 ce
  have d := flatPanel u r.1 3 4 de
  have m := Central.Exchange.panelRate u r
  have l : centerTest B 2 3 X ≤ 2*(340*ε)^2+8*L := r.1 cd
  have k : centerTest B 2 4 X ≤ 2*(340*ε)^2+8*L := r.1 ce
  have t : centerTest B 3 4 X ≤ 2*(340*ε)^2+8*L := r.1 de
  rw [lampCostEq,evalLamp,rateLamp,off,axes,corners]
  linarith only [m 0 1,m 0 2,m 0 3,m 0 4,m 1 2,m 1 3,m 1 4,
    a 0,a 1,a 2,a 3,a 4,b,c,d,l,k,t]

theorem plainInvoice (u : Raw B D ε)
    (h : ∀ j : Track n, Combo D (track B j X) L)
    (g : ∀ j t, Combo D (probeAt B n 0 j t X) L) :
    (∑ j, factor j * slotPrice B n j X) ≤
      (n+1:ℝ)*(1/324*Central.Exchange.shearRate ε L + (1/64+1+16/9)*rateLamp ε L) + 257*Central.rateTip ε L := by
  have l (j : Fin 3) : slotPrice B n (.inl j) X ≤
      (n+1:ℝ)*(if j = 0 then Central.Exchange.shearRate ε L else rateLamp ε L) := by
    rw [slotLane]
    apply le_trans (b:=∑ _t : Fin (n+1), if j = 0 then Central.Exchange.shearRate ε L else rateLamp ε L)
    · apply sum_le_sum
      intro t _
      rw [lanePrice]
      split
      · exact Central.Exchange.shearBound u (h (j,t))
      · exact boundLamp u (h (j,t))
    · simp
  have m : (∑ j : Fin 4, slotPrice B n (.inr (.inl j)) X) ≤
      4*((n+1:ℝ)*rateLamp ε L) := by
    apply le_trans (b:=∑ _j : Fin 4, ∑ _t : Fin (n+1), rateLamp ε L)
    · apply sum_le_sum
      intro j _
      rw [slotMove]
      exact sum_le_sum fun t _ => boundLamp u (g j t)
    · simp
  have t (j : Fin 2) : slotPrice B n (.inr (.inr j)) X ≤ Central.rateTip ε L := by
    rw [slotTip]
    exact Central.boundTip u (h (0,tipTime n j)).1
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have l₀ := l 0
  have l₁ := l 1
  have l₂ := l 2
  norm_num only [if_true,if_pos rfl,if_neg (by decide : (1 : Fin 3) ≠ 0),
    if_neg (by decide : (2 : Fin 3) ≠ 0)] at l₀ l₁ l₂
  have m₁ : ∑ j : Fin 4, factor (.inr (.inl j)) * slotPrice B n (.inr (.inl j)) X =
      4/9 * ∑ j : Fin 4, slotPrice B n (.inr (.inl j)) X := by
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

def reduced (n k : ℕ) : ℝ := (101/100*k+1:ℝ)*(243*(n:ℝ)+2)*4+202*14^2

theorem plainUnit (u : Raw B D (2*θ)) (hd : IsSelfAdjoint D) (hi : i ≤ k) (n : ℕ) :
    (∑ j, factor j * slotPrice B n j ((Weighted.block B n ^ i) (D^2))) ≤
      (n+1:ℝ)*(1/324*Central.Exchange.shearRate (2*θ) (reduced n k * θ^2) + (1/64+1+16/9)*rateLamp (2*θ) (reduced n k * θ^2)) +
        257*Central.rateTip (2*θ) (reduced n k * θ^2) := by
  have m := mul_le_mul_of_nonneg_left (Central.billSmall u n)
    (show (0:ℝ) ≤ 101/100*k+1 by positivity)
  have p := bill_pos B D n
  apply plainInvoice u
  · intro j
    have a := (mixed_track B j).mul ((mixed_block B n).pow i)
    apply combo a hd
    rw [Module.End.mul_apply]
    unfold reduced
    linarith only [pot_track B D ((Weighted.block B n ^ i) D) j,pot_blocks B D n i,m,
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) p,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) p,sq_nonneg θ]
  · intro j t
    have ht : disp (out B j) D ≤ 7*(2*θ) := by rw [out,disp_inv]; exact u.moveG _
    rw [probeAt,pow_zero,Module.End.mul_apply,Module.End.mul_apply,Module.End.one_apply]
    apply combo (mixed_probe B n i j t) hd
    unfold reduced
    linarith only [Central.probeBudget hi B D j t,m,pow_le_pow_left₀ (disp_pos _ _) ht 2]

def netNode (n k : ℕ) : ℝ :=
  (n+1:ℝ)*(1/324*Central.Exchange.shearRate 2 (reduced n k) + (1/64+1+16/9)*rateLamp 2 (reduced n k)) +
    257*Central.rateTip 2 (reduced n k) + 25*(2*628^2 + 8*reduced n k)

def netTotal (n k : ℕ) : ℝ := 32/3 * netNode n k

theorem netRate (u : Raw B D (2*θ)) (hd : IsSelfAdjoint D) (hi : i ≤ k) (n : ℕ) :
    node B n ((Weighted.block B n ^ i) (D^2)) ≤ netNode n k * θ^2 := by
  have m := mul_le_mul_of_nonneg_left (Central.billSmall u n)
    (show (0:ℝ) ≤ 101/100*k+1 by positivity)
  have p := bill_pos B D n
  have h : Combo D ((Weighted.block B n ^ i) (D^2)) (reduced n k*θ^2) := by
    apply combo ((mixed_block B n).pow i) hd
    unfold reduced
    linarith only [pot_blocks B D n i,m,p,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) p,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) p,sq_nonneg θ]
  have t (j : Option (Fin 4)) (v : Fin 5) :
      spot B j v ((Weighted.block B n ^ i) (D^2)) ≤
        2*(628*θ)^2 + 8*(reduced n k*θ^2) := by
    have hx : disp (view B j) D ≤ 7*(2*θ) := by
      rcases j with _ | j
      · have z := disp_pow B.r 0 D
        rw [pow_zero,Nat.cast_zero,zero_mul] at z
        exact z.trans (mul_nonneg (by norm_num) u.pos)
      change disp (out B j) D ≤ _
      rw [out,disp_inv]
      exact u.moveG _
    have w := (u.orders v).right (view B j)
    rw [one_mul] at w
    exact h.1 (w.mono (by linarith only [hx] : _ ≤ 628*θ))
  have a := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun v _ => t j v
  rw [nodeApply]
  apply (add_le_add (plainUnit u hd hi n) a).trans_eq
  simp only [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  unfold netNode Central.Exchange.shearRate rateLamp Central.rateTip
  ring

theorem netBill (u : Raw B D (2*θ)) (hd : IsSelfAdjoint D) (n k : ℕ) :
    outlay B n k (D^2) ≤ netTotal n k * θ^2 := by
  have p : 0 ≤ netNode n k := by
    unfold netNode Central.Exchange.shearRate rateLamp Central.rateTip reduced
    positivity
  rw [outlayEq]
  apply (sum_le_sum (s:=univ) fun j (_ : j ∈ (univ : Finset (Fin (k+1)))) =>
    mul_le_mul_of_nonneg_left (netRate u hd (Nat.le_of_lt_succ j.isLt) n)
      (levelBase (k-j.val)).1).trans
  rw [← sum_mul,netTotal,mul_assoc]
  exact mul_le_mul_of_nonneg_right (levelFin k) (by positivity)

#print axioms netBill
end

end MIPStar.Connes.Phase3Obstruction.Positive
