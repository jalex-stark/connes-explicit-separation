import Connes.Phase3Obstruction.FarePick

/-!
The price at stage i depends on the number of cycles already
traversed. Sum this increasing affine upper bound against the
discount for each remaining lifetime separately.
-/
namespace MIPStar.Connes.Phase3Obstruction.Halo
open Credit (localChecks checksEq)
open Model (reduced)
open Brisk (extra extraRate reserve reserveStep first last sumEq lastPos rateTip)
open AltPort Crown Weighted Hinge Accel FiveSharp Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 960000
set_option maxRecDepth 12000
noncomputable section
variable {d i : ℕ} [NeZero d] {D : CMatrix d} {B : Base d} {θ : ℝ}

def rate (i : ℕ) : ℝ := 404000000000 + 16600000000*i

theorem rate_bound (i : ℕ) : Fare.fullRate 50000 i ≤ rate i := by
  norm_num [Fare.fullRate,extra,Fare.netNode,Fare.rateLamp,Fare.shearRate,reduced,rateTip,rate]
  linarith only [Nat.cast_nonneg (α:=ℝ) i]

def billAt (i : ℕ) : ℕ → ℝ
  | 0 => rate i
  | m+1 => billAt (i+1) m + levelFee (m+1)*rate i

variable {n : ℕ}

theorem reserveAt (u : Raw B D (2*θ)) (hd : IsSelfAdjoint D) (hn : n = 50000) (m : ℕ) :
    reserve B n m ((Weighted.block B n ^ i) (D^2)) +
      levelFee m * last B n ((Weighted.block B n ^ i) (D^2)) ≤
      billAt i m * θ^2 := by
  have h (i m : ℕ) :
      levelFee m * (first B n ((Weighted.block B n ^ i) (D^2)) +
        last B n ((Weighted.block B n ^ i) (D^2))) ≤ levelFee m * (rate i * θ^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (show Fare.fullRate n i ≤ rate i by rw [hn]; exact rate_bound i) (sq_nonneg θ)) (levelBase m).1)
    rw [sumEq,Fare.fullRate,add_mul]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [Fare.netRate u hd (le_refl i) n,extraRate u hd (le_refl i) n]) (levelBase _).1
  induction m generalizing i with
  | zero =>
    rw [reserve,billAt,show levelFee 0 = 1 by norm_num [levelFee,level],one_mul]
    simpa only [show levelFee 0 = 1 by norm_num [levelFee,level],one_mul] using h i 0
  | succ m ih =>
    have a := ih (i:=i+1)
    rw [pow_succ',Module.End.mul_apply] at a
    rw [reserveStep,billAt]
    linarith only [a,h i (m+1)]

theorem bill (u : Raw B D (2*θ)) (hd : IsSelfAdjoint D) (n k : ℕ) (hn : n = 50000) :
    reserve B n k (D^2) ≤ billAt 0 k * θ^2 := by
  have a := reserveAt u hd (i:=0) hn k
  rw [pow_zero,Module.End.one_apply] at a
  have hp : 0 ≤ D^2 := by simpa only [hd.star_eq, sq] using star_mul_self_nonneg D
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (levelBase k).1 (lastPos B n hp))) a

#print axioms bill
end
end MIPStar.Connes.Phase3Obstruction.Halo
