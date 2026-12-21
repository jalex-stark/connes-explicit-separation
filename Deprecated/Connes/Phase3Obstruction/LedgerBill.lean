import Deprecated.Connes.Phase3Obstruction.LedgerInvoice

/-! Apply the reserve argument of BriskBill with independent motion and shear scales.
The nonflat, flat and tip estimates retain the original hypothesis. -/
namespace MIPStar.Connes.Phase3Obstruction.Ledger
open AltPort Crown Weighted Hinge Accel FiveSharp Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Brisk (baseCost rateTip boundTip)
open Fare (Tuned tuned)
open Model (pathPos potTrack potBlocks probeBudget)
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} [NeZero d] {X D : CMatrix d} {B : Base d} {ε L s x y : ℝ}

open Central.Exchange (Combo combo)
open Credit (localChecks checksEq)
open Brisk (reserve first last lastPos reserveStep sumEq)

def extra (ε L : ℝ) :=
  64*rateTip ε L + 25*(2*(314*ε)^2 + 8*L)

def fullRate (n k : ℕ) (ε s x y : ℝ) :=
  baseRate n ε s (load n k ε x y) + 2/9*extra ε (load n k ε x y)

def totalRate (n k : ℕ) (ε s x y : ℝ) :=
  32/3*fullRate n k ε s x y

theorem extraRate (u : Raw B D ε) (w : Motion B D x y) (hd : IsSelfAdjoint D) (hi : i ≤ k) (n : ℕ) :
    localChecks B n ((Weighted.block B n ^ i) (D^2)) ≤ extra ε (load n k ε x y) := by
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
  apply (add_le_add (mul_le_mul_of_nonneg_left (boundTip u h.1)
    (by norm_num : (0:ℝ) ≤ 64)) a).trans_eq
  simp only [sum_const,card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  unfold extra rateTip
  ring

theorem reserveAt (u : Raw B D ε) (v : Shear B D s) (w : Motion B D x y) (hd : IsSelfAdjoint D) (n : ℕ)
    {m : ℕ} (hi : i+m ≤ k) :
    reserve B n m ((Weighted.block B n ^ i) (D^2)) +
      levelFee m * last B n ((Weighted.block B n ^ i) (D^2)) ≤
      (∑ j ∈ range (m+1), levelFee j) * (fullRate n k ε s x y) := by
  have h {i : ℕ} (hi : i ≤ k) (m : ℕ) :
      levelFee m * (first B n ((Weighted.block B n ^ i) (D^2)) +
        last B n ((Weighted.block B n ^ i) (D^2))) ≤ levelFee m * (fullRate n k ε s x y) := by
    rw [sumEq,fullRate]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [netRate u v w hd hi n,extraRate u w hd hi n]) (levelBase _).1
  induction m generalizing i with
  | zero =>
    rw [reserve,sum_range_one,show levelFee 0 = 1 by norm_num [levelFee,level],one_mul,one_mul]
    simpa only [show levelFee 0 = 1 by norm_num [levelFee,level],one_mul] using h (i:=i) (by omega) 0
  | succ m ih =>
    have a := ih (i:=i+1) (by omega)
    rw [pow_succ',Module.End.mul_apply] at a
    rw [reserveStep,sum_range_succ]
    linarith only [a,h (i:=i) (by omega) (m+1)]

theorem bill (u : Raw B D ε) (v : Shear B D s) (w : Motion B D x y) (hd : IsSelfAdjoint D) (n k : ℕ) :
    reserve B n k (D^2) ≤ totalRate n k ε s x y := by
  have p : 0 ≤ fullRate n k ε s x y := by
    have hx := (disp_pos _ _).trans w.a
    have hy := (disp_pos _ _).trans w.y
    unfold fullRate extra baseRate Fare.shearRate Fare.rateLamp rateTip load path
    positivity
  have a := reserveAt u v w hd n (i:=0) (k:=k) (m:=k) (by omega)
  rw [pow_zero,Module.End.one_apply] at a
  rw [totalRate]
  apply le_trans _ (mul_le_mul_of_nonneg_right (levelBound (k+1)) p)
  have hp : 0 ≤ D^2 := by simpa only [hd.star_eq, sq] using star_mul_self_nonneg D
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (levelBase k).1 (lastPos B n hp))) a

#print axioms bill
end
end MIPStar.Connes.Phase3Obstruction.Ledger
