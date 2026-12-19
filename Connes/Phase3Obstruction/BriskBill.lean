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

def fullRate (n k : ℕ) := netNode n k + 2/9 * extra n k

def totalRate (n k : ℕ) := 32/3 * fullRate n k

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

theorem reserveAt (u : Raw B D (2*θ)) (hd : IsSelfAdjoint D) (n : ℕ)
    {m : ℕ} (hi : i+m ≤ k) :
    reserve B n m ((Weighted.block B n ^ i) (D^2)) +
      levelFee m * last B n ((Weighted.block B n ^ i) (D^2)) ≤
      (∑ j ∈ range (m+1), levelFee j) * (fullRate n k * θ^2) := by
  have h {i : ℕ} (hi : i ≤ k) (m : ℕ) :
      levelFee m * (first B n ((Weighted.block B n ^ i) (D^2)) +
        last B n ((Weighted.block B n ^ i) (D^2))) ≤ levelFee m * (fullRate n k * θ^2) := by
    rw [sumEq,fullRate,add_mul]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [netRate u hd hi n,extraRate u hd hi n]) (levelBase _).1
  induction m generalizing i with
  | zero =>
    rw [reserve,sum_range_one,show levelFee 0 = 1 by norm_num [levelFee,level],one_mul,one_mul]
    simpa only [show levelFee 0 = 1 by norm_num [levelFee,level],one_mul] using h (i:=i) (by omega) 0
  | succ m ih =>
    have a := ih (i:=i+1) (by omega)
    rw [pow_succ',Module.End.mul_apply] at a
    rw [reserveStep,sum_range_succ]
    linarith only [a,h (i:=i) (by omega) (m+1)]

theorem bill (u : Raw B D (2*θ)) (hd : IsSelfAdjoint D) (n k : ℕ) :
    reserve B n k (D^2) ≤ totalRate n k * θ^2 := by
  have p : 0 ≤ fullRate n k := by
    unfold fullRate extra netNode Central.Exchange.shearRate rateLamp
      rateTip reduced
    positivity
  have a := reserveAt u hd n (i:=0) (k:=k) (m:=k) (by omega)
  rw [pow_zero,Module.End.one_apply] at a
  rw [totalRate,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (levelBound (k+1)) (mul_nonneg p (sq_nonneg θ)))
  have hp : 0 ≤ D^2 := by simpa only [hd.star_eq, sq] using star_mul_self_nonneg D
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (levelBase k).1 (lastPos B n hp))) a

#print axioms bill
end
end MIPStar.Connes.Phase3Obstruction.Brisk
