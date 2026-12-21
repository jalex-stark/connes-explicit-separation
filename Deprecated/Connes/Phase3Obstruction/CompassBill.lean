import Deprecated.Connes.Phase3Obstruction.CompassInvoice

/-! Use AtlasBill with the tighter panel rate. -/
namespace MIPStar.Connes.Phase3Obstruction.Compass
open Atlas (Prices Fine rateTip boundTip)
open AltPort Crown Weighted Hinge Accel FiveSharp Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Brisk (baseCost)
open Ledger (Shear Motion load)
open Fare (Tuned tuned)
open Model (pathPos potTrack potBlocks probeBudget)
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} [NeZero d] {X D : CMatrix d} {B : Base d} {ε L s x y β : ℝ} {p : Prices}

open Central.Exchange (Combo combo)
open Credit (localChecks checksEq)
open Brisk (reserve first last lastPos reserveStep sumEq)

def extra (ε β L : ℝ) :=
  64*rateTip ε β L + 25*(2*(314*ε)^2 + 8*L)

def fullRate (n k : ℕ) (ε s x y : ℝ) (p : Prices) (β : ℝ) :=
  baseRate n ε s x y p β (load n k ε x y) + 2/9*extra ε β (load n k ε x y)

def totalRate (n k : ℕ) (ε s x y : ℝ) (p : Prices) (β : ℝ) :=
  32/3*fullRate n k ε s x y p β

theorem extraRate (u : Raw B D ε) (w : Motion B D x y) (b : Basic B D β) (hd : IsSelfAdjoint D) (hi : i ≤ k) (n : ℕ) :
    localChecks B n ((Weighted.block B n ^ i) (D^2)) ≤ extra ε β (load n k ε x y) := by
  have m := mul_le_mul_of_nonneg_left (w.pathBound n)
    (show (0:ℝ) ≤ 101/100*k+1 by positivity)
  have p := pathPos B D n
  have h : Combo D ((Weighted.block B n ^ i) (D^2)) (load n k ε x y) := by
    apply combo ((mixed_block B n).pow i) hd
    unfold load
    linarith only [potBlocks B D n i,m,p,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) p,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) p,sq_nonneg (7*ε)]
  have t (j : Option (Fin 4)) (v : Fin 5) :
      spot B j v ((Weighted.block B n ^ i) (D^2)) ≤
        2*(314*ε)^2 + 8*(load n k ε x y) := by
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
    exact h.1 (w.mono (by linarith only [hx] : _ ≤ 314*ε))
  have a := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun v _ => t j v
  rw [checksEq,Aggregate.slotTip,tipTime,if_pos rfl,track_zero]
  apply (add_le_add (mul_le_mul_of_nonneg_left (boundTip u b h.1)
    (by norm_num : (0:ℝ) ≤ 64)) a).trans_eq
  simp only [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  unfold extra rateTip
  ring

theorem reserveAt (u : Raw B D ε) (v : Shear B D s) (w : Motion B D x y) (f : Fine B D p) (b : Basic B D β) (hd : IsSelfAdjoint D) (n : ℕ)
    {m : ℕ} (hi : i+m ≤ k) :
    reserve B n m ((Weighted.block B n ^ i) (D^2)) +
      levelFee m * last B n ((Weighted.block B n ^ i) (D^2)) ≤
      (∑ j ∈ range (m+1), levelFee j) * (fullRate n k ε s x y p β) := by
  have h {i : ℕ} (hi : i ≤ k) (m : ℕ) :
      levelFee m * (Brisk.first B n ((Weighted.block B n ^ i) (D^2)) +
        last B n ((Weighted.block B n ^ i) (D^2))) ≤ levelFee m * (fullRate n k ε s x y p β) := by
    rw [sumEq,fullRate]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [netRate u v w f b hd hi n,extraRate u w b hd hi n]) (levelBase _).1
  induction m generalizing i with
  | zero =>
    rw [reserve,sum_range_one,show levelFee 0 = 1 by norm_num [levelFee,level],one_mul,one_mul]
    simpa only [show levelFee 0 = 1 by norm_num [levelFee,level],one_mul] using h (i:=i) (by omega) 0
  | succ m ih =>
    have a := ih (i:=i+1) (by omega)
    rw [pow_succ',Module.End.mul_apply] at a
    rw [reserveStep,sum_range_succ]
    linarith only [a,h (i:=i) (by omega) (m+1)]

theorem bill (u : Raw B D ε) (v : Shear B D s) (w : Motion B D x y) (f : Fine B D p) (b : Basic B D β) (hd : IsSelfAdjoint D) (n k : ℕ) :
    reserve B n k (D^2) ≤ totalRate n k ε s x y p β := by
  have a := reserveAt u v w f b hd n (i:=0) (k:=k) (m:=k) (by omega)
  rw [pow_zero,Module.End.one_apply] at a
  have hp : 0 ≤ D^2 := by simpa only [hd.star_eq, sq] using star_mul_self_nonneg D
  have A := le_trans (le_add_of_nonneg_right (mul_nonneg (levelBase k).1 (lastPos B n hp))) a
  have F : 0 ≤ fullRate n k ε s x y p β := by
    by_contra! H
    have S : 0 < ∑ j ∈ range (k+1), levelFee j := by
      apply Finset.sum_pos _ (nonempty_range_iff.mpr (by omega))
      intro j _
      unfold levelFee
      have t := levelPos j
      positivity
    exact (not_lt_of_ge ((Brisk.reservePos B n k hp).trans A)) (mul_neg_of_pos_of_neg S H)
  exact A.trans (mul_le_mul_of_nonneg_right (levelBound (k+1)) F)

#print axioms bill
end
end MIPStar.Connes.Phase3Obstruction.Compass
