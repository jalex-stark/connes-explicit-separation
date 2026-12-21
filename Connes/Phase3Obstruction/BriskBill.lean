import Connes.Phase3Obstruction.BriskReserve
import Connes.Phase3Obstruction.BriskInvoice

/-! Evaluate the reserve on the initial input. The additional endpoint
and order charges use AggregateRate's pointwise estimates again. -/
namespace MIPStar.Connes.Phase3Obstruction.Brisk
open Credit (localChecks checksEq)
open Model (rateLamp pathSmall pathPos potTrack potBlocks probeBudget reduced)
open Central.Exchange (Combo combo)
open AltPort Crown Weighted Hinge Accel FiveSharp Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 680000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} [NeZero d] {X D : CMatrix d} {B : Base d} {ε L θ : ℝ}

def extra (n k : ℕ) :=
  64*rateTip 2 (reduced n k) + 25*(2*628^2 + 8*reduced n k)

theorem extraRate (u : Raw B D (2*θ)) (hd : IsSelfAdjoint D) (hi : i ≤ k) (n : ℕ) :
    localChecks B n ((Weighted.block B n ^ i) (D^2)) ≤ extra n k * θ^2 := by
  have m := mul_le_mul_of_nonneg_left (pathSmall u n)
    (show (0:ℝ) ≤ 101/100*k+1 by positivity)
  have p := pathPos B D n
  have h : Combo D ((Weighted.block B n ^ i) (D^2)) (reduced n k*θ^2) := by
    apply combo ((mixed_block B n).pow i) hd
    unfold reduced
    linarith only [potBlocks B D n i,m,p,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) p,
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
  rw [checksEq,Aggregate.slotTip,tipTime,if_pos rfl,track_zero]
  apply (add_le_add (mul_le_mul_of_nonneg_left (boundTip u h.1)
    (by norm_num : (0:ℝ) ≤ 64)) a).trans_eq
  simp only [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  unfold extra rateTip
  ring

end
end MIPStar.Connes.Phase3Obstruction.Brisk
