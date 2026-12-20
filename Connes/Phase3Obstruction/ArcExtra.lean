import Connes.Phase3Obstruction.ArcInvoice

/-! Use the first moment also on the checks in NorthBill. -/
namespace MIPStar.Connes.Phase3Obstruction.Arc
open Solar.Paid (first last lastPos reserve reserveStep reservePos)
open Solar.Invoice (baseCost sumEq)
open Atlas (Prices Fine rateTip boundTip)
open AltPort Crown Weighted Hinge Accel FiveSharp Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Ledger (Shear Motion load)
open Model (pathPos potTrack potBlocks probeBudget)
open North (extra)
open Credit (localChecks checksEq)
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000
noncomputable section
variable {d n k i : ℕ} [NeZero d] {X D : CMatrix d} {B : Base d} {ε L s x y β a : ℝ} {p : Prices}

theorem extraRate (u : Raw B D ε) (w : Motion B D x y) (b : Basic B D β) (hd : IsSelfAdjoint D) (hi : i ≤ k) (n : ℕ) :
    localChecks B n ((Weighted.block B n ^ i) (D^2)) ≤ extra ε β ((load n k ε x y)/2) := by
  have m := mul_le_mul_of_nonneg_left (w.pathBound n)
    (show (0:ℝ) ≤ 101/100*k+1 by positivity)
  have p := pathPos B D n
  have h : Rate D ((Weighted.block B n ^ i) (D^2)) ((load n k ε x y)/2) := by
    apply plain ((mixed_block B n).pow i) hd
    unfold load
    linarith only [potBlocks B D n i,m,p,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) p,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) p,sq_nonneg (7*ε)]
  have t (j : Option (Fin 4)) (v : Fin 5) :
      spot B j v ((Weighted.block B n ^ i) (D^2)) ≤
        2*(314*ε)^2 + 8*((load n k ε x y)/2) := by
    have hx : disp (view B j) D ≤ 7*ε := by
      rcases j with _ | j
      · have z := disp_pow B.r 0 D
        rw [pow_zero,Nat.cast_zero,zero_mul] at z
        exact z.trans (mul_nonneg (by norm_num) u.pos)
      change disp (out B j) D ≤ _
      rw [out,disp_inv]
      exact u.moveG _
    have w := (u.orders v).right (view B j)
    rw [one_mul] at w
    exact h (w.mono (by linarith only [hx] : _ ≤ 314*ε))
  have a := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun v _ => t j v
  rw [checksEq,Aggregate.slotTip,tipTime,if_pos rfl,track_zero]
  apply (add_le_add (mul_le_mul_of_nonneg_left (boundTip u b h)
    (by norm_num : (0:ℝ) ≤ 64)) a).trans_eq
  simp only [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  unfold extra rateTip
  ring

def fullRate (a : ℝ) (n k : ℕ) (ε s x y : ℝ) (p : Prices) (β : ℝ) :=
  baseRate a n ε s x y p β (load n k ε x y) + 2/9*extra ε β (load n k ε x y/2)

theorem delta (a : ℝ) (n k : ℕ) (ε s x y : ℝ) (p : Prices) (β : ℝ) :
    fullRate a n (k+1) ε s x y p β =
      fullRate a n k ε s x y p β + (fullRate a n 1 ε s x y p β-fullRate a n 0 ε s x y p β) := by
  simp only [fullRate,baseRate,extra,rateTip,lampRate,pairRate,plainRate,shearRate,load,Nat.cast_add,Nat.cast_zero,Nat.cast_one]
  ring

#print axioms extraRate
#print axioms delta
end
end MIPStar.Connes.Phase3Obstruction.Arc
