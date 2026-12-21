import Connes.Phase3Obstruction.Meter
import Deprecated.Connes.Phase3Obstruction.FleetRate
import Deprecated.Connes.Phase3Obstruction.Distance

/-! Declarations formerly in `Connes.Phase3Obstruction.Meter` that no main theorem uses. -/

/-!
Charge the five local order tests also at the four translated starts.
This makes the shorter orbit estimate available at the weighted points
that matter for the movement and mixed estimates.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 540000
set_option maxRecDepth 12000
noncomputable section
variable {d n k : ℕ} {B : Base d} {D X : CMatrix d} {q θ : ℝ}

def node (B : Base d) (n : ℕ) : Charge d :=
  (∑ j : Slot, factor j • slotPrice B n j) + ∑ j, ∑ i, spot B j i

theorem nodeApply (B : Base d) (n : ℕ) (X : CMatrix d) : node B n X =
    (∑ j, factor j * slotPrice B n j X) + ∑ j, ∑ i, spot B j i X := by
  simp only [node,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

variable [NeZero d]

theorem slotChargePos (B : Base d) (n : ℕ) (hp : 0 ≤ X) (j : Slot) :
    0 ≤ factor j * slotPrice B n j X :=
  mul_nonneg (factorPos _) (slotPositive B n j hp)

theorem nodePos (B : Base d) (n : ℕ) (hp : 0 ≤ X) : 0 ≤ node B n X := by
  rw [nodeApply]
  exact add_nonneg (sum_nonneg fun j _ => slotChargePos B n hp j)
    (sum_nonneg fun j _ => sum_nonneg fun i _ => spotPos B hp j i)

theorem nodeSlot (hp : 0 ≤ X) (h : node B n X ≤ q^2) (j : Slot) :
    factor j * slotPrice B n j X ≤ q^2 := by
  rw [nodeApply] at h
  exact (single_le_sum (f:=fun i => factor i * slotPrice B n i X)
    (fun i _ => slotChargePos B n hp i) (mem_univ j)).trans
      ((le_add_of_nonneg_right (sum_nonneg fun a _ => sum_nonneg fun i _ => spotPos B hp a i)).trans h)

theorem nodeOrders (hp : 0 ≤ X) (h : node B n X ≤ q^2) : Orders B q X := by
  rw [nodeApply] at h
  intro j i
  exact (single_le_sum (f:=fun i => spot B j i X)
    (fun i _ => spotPos B hp j i) (mem_univ i)).trans
    ((single_le_sum (f:=fun j => ∑ i, spot B j i X)
      (fun j _ => sum_nonneg fun i _ => spotPos B hp j i) (mem_univ j)).trans
      ((le_add_of_nonneg_left (sum_nonneg fun j _ => slotChargePos B n hp j)).trans h))

end
end MIPStar.Connes.Phase3Obstruction
