import Connes.Phase3Obstruction.BriskBill
import Deprecated.Connes.Phase3Obstruction.BriskReserve
import Deprecated.Connes.Phase3Obstruction.BriskInvoice

/-! Declarations formerly in `Connes.Phase3Obstruction.BriskBill` that no main theorem uses. -/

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

def fullRate (n k : ℕ) := netNode n k + 2/9 * extra n k

def totalRate (n k : ℕ) := 32/3 * fullRate n k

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
