import Connes.Phase3Obstruction.AggregateQuotas

/-! Split a unit's charges into those at its initial point and
those at the result. Some endpoint and order charges are paid
twice to retain the simple tests at recuts. -/
namespace MIPStar.Connes.Phase3Obstruction.Credit
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 790000
set_option maxRecDepth 12000
noncomputable section
variable {d n : ℕ} {B : Base d} {X : CMatrix d} {q : ℝ}

def localChecks (B : Base d) (n : ℕ) : Charge d :=
  (64:ℝ) • Aggregate.slotPrice B n (.inr (.inr 0)) + ∑ j, ∑ i, spot B j i

theorem checksEq (B : Base d) (n : ℕ) (X : CMatrix d) :
    localChecks B n X = 64*Aggregate.slotPrice B n (.inr (.inr 0)) X + ∑ j, ∑ i, spot B j i X := by
  simp only [localChecks,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

variable [NeZero d]

theorem ordPos (B : Base d) (hp : 0 ≤ X) : 0 ≤ ∑ j, ∑ i, spot B j i X :=
  sum_nonneg fun j _ => sum_nonneg fun i _ => spotPos B hp j i

theorem checkPos (B : Base d) (n : ℕ) (hp : 0 ≤ X) : 0 ≤ localChecks B n X := by
  rw [checksEq]
  exact add_nonneg (mul_nonneg (by norm_num) (Aggregate.slotPositive B n _ hp)) (ordPos B hp)

theorem readChecks (hp : 0 ≤ X) (hu : X ≤ 1) (hq : 0 ≤ q) (h : localChecks B n X ≤ q^2) :
    Orders B q X ∧ Passed X q (smallTest B) := by
  rw [checksEq] at h
  constructor
  · intro j i
    exact (single_le_sum (f:=fun i => spot B j i X)
      (fun i _ => spotPos B hp j i) (mem_univ i)).trans
      ((single_le_sum (f:=fun j => ∑ i, spot B j i X)
        (fun j _ => sum_nonneg fun i _ => spotPos B hp j i) (mem_univ j)).trans
        (by linarith only [h,Aggregate.slotPositive B n (.inr (.inr 0)) hp]))
  · rw [Aggregate.slotTip,tipTime,if_pos rfl,track_zero] at h
    apply extras_bound B hp hu hq
    linarith only [h,ordPos B hp]

#print axioms readChecks
end
end MIPStar.Connes.Phase3Obstruction.Credit
