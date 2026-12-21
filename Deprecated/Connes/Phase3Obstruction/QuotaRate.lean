import Deprecated.Connes.Phase3Obstruction.Quotas

/-! Bound the geometrically weighted charge on the initial weight. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 570000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} [NeZero d] {B : Base d} {D X : CMatrix d} {θ : ℝ}

def perNode (n k : ℕ) : ℝ :=
  (n+1:ℝ)*(1/36*shearRate 2 (potUnits n k) + (1/64+1+4/9)*lampRate 2 (potUnits n k)) +
    257*tipRate 2 (potUnits n k) + 25*(2*628^2 + 8*potUnits n k)

def totalNode (n k : ℕ) : ℝ := 32/3 * perNode n k

theorem nodeRate (u : Raw B D (2*θ)) (hd : IsSelfAdjoint D) (hi : i ≤ k) (n : ℕ) :
    node B n ((Weighted.block B n ^ i) (D^2)) ≤ perNode n k * θ^2 := by
  have m := mul_le_mul_of_nonneg_left (u.bill_bound n)
    (show (0:ℝ) ≤ 2*k+1 by positivity)
  have p := bill_pos B D n
  have h : Rate D ((Weighted.block B n ^ i) (D^2)) (potUnits n k*θ^2) := by
    apply standardRate ((mixed_block B n).pow i) hd
    unfold potUnits
    linarith only [pot_blocks B D n i,m,p,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) p,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) p,sq_nonneg θ]
  have t (j : Option (Fin 4)) (v : Fin 5) :
      spot B j v ((Weighted.block B n ^ i) (D^2)) ≤
        2*(628*θ)^2 + 8*(potUnits n k*θ^2) := by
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
    exact h (w.mono (by linarith only [hx] : _ ≤ 628*θ))
  have a := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun v _ => t j v
  rw [nodeApply]
  apply (add_le_add (fleetUnit u hd hi n) a).trans_eq
  simp only [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  unfold perNode shearRate lampRate tipRate
  ring

theorem totalRate (u : Raw B D (2*θ)) (hd : IsSelfAdjoint D) (n k : ℕ) :
    outlay B n k (D^2) ≤ totalNode n k * θ^2 := by
  have p : 0 ≤ perNode n k := by
    unfold perNode shearRate lampRate tipRate potUnits
    positivity
  rw [outlayEq]
  apply (sum_le_sum (s:=univ) fun j (_ : j ∈ (univ : Finset (Fin (k+1)))) =>
    mul_le_mul_of_nonneg_left (nodeRate u hd (Nat.le_of_lt_succ j.isLt) n)
      (levelBase (k-j.val)).1).trans
  rw [← sum_mul,totalNode,mul_assoc]
  exact mul_le_mul_of_nonneg_right (levelFin k) (by positivity)

#print axioms totalRate
end
end MIPStar.Connes.Phase3Obstruction
