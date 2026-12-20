import Connes.Phase3Obstruction.ArcExtra

/-! Keep the true number of completed blocks before each test.
Because the price is affine in the number, two finite sums suffice. -/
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

def weight : ℕ → ℝ
  | 0 => 1
  | m+1 => weight m + levelFee (m+1)

def age : ℕ → ℝ
  | 0 => 0
  | m+1 => age m + weight m

def subtotal (a : ℝ) (n k : ℕ) (ε s x y : ℝ) (p : Prices) (β : ℝ) :=
  weight k * fullRate a n 0 ε s x y p β +
    age k * (fullRate a n 1 ε s x y p β - fullRate a n 0 ε s x y p β)

theorem reserveAt (ha : 1 ≤ a) (u : Raw B D ε) (v : Shear B D s) (w : Motion B D x y)
    (f : Fine B D p) (b : Basic B D β) (hd : IsSelfAdjoint D) (n i m : ℕ) :
    reserve B n m ((Weighted.block B n ^ i) (D^2)) +
      levelFee m * last B n ((Weighted.block B n ^ i) (D^2)) ≤
      weight m * fullRate a n i ε s x y p β +
        age m * (fullRate a n 1 ε s x y p β-fullRate a n 0 ε s x y p β) := by
  have h (i m : ℕ) :
      levelFee m * (first B n ((Weighted.block B n ^ i) (D^2)) +
        last B n ((Weighted.block B n ^ i) (D^2))) ≤ levelFee m * fullRate a n i ε s x y p β := by
    rw [sumEq,fullRate]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [netRate ha u v w f b hd (le_refl i) n,extraRate u w b hd (le_refl i) n]) (levelBase _).1
  induction m generalizing i with
  | zero =>
    rw [reserve,weight,age,zero_mul,add_zero,show levelFee 0 = 1 by norm_num [levelFee,level],one_mul,one_mul]
    simpa only [show levelFee 0 = 1 by norm_num [levelFee,level],one_mul] using h i 0
  | succ m ih =>
    have t := ih (i+1)
    rw [pow_succ',Module.End.mul_apply,delta a n i] at t
    rw [reserveStep,age,weight]
    linarith only [t,h i (m+1)]

theorem partialBill (ha : 1 ≤ a) (u : Raw B D ε) (v : Shear B D s) (w : Motion B D x y) (f : Fine B D p) (b : Basic B D β) (hd : IsSelfAdjoint D) (n k : ℕ) :
    reserve B n k (D^2) ≤ subtotal a n k ε s x y p β := by
  have a := reserveAt ha u v w f b hd n 0 k
  rw [pow_zero,Module.End.one_apply] at a
  have hp : 0 ≤ D^2 := by simpa only [hd.star_eq, sq] using star_mul_self_nonneg D
  have A := le_trans (le_add_of_nonneg_right (mul_nonneg (levelBase k).1 (lastPos B n hp))) a
  exact A

#print axioms partialBill
end
end MIPStar.Connes.Phase3Obstruction.Arc
