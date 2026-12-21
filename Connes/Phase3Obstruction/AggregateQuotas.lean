import Connes.Phase3Obstruction.AggregateFleet

/-!
Apply the same geometric weights and order checks as Meter
and Quotas to the new slot prices.
-/
namespace MIPStar.Connes.Phase3Obstruction.Aggregate
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 540000
set_option maxRecDepth 12000
noncomputable section
variable {d n k : ℕ} {B : Base d} {D X : CMatrix d} {q θ : ℝ}

variable [NeZero d]

theorem slotChargePos (B : Base d) (n : ℕ) (hp : 0 ≤ X) (j : Slot) :
    0 ≤ factor j * slotPrice B n j X :=
  mul_nonneg (factorPos _) (slotPositive B n j hp)

end

open AltPort Crown Weighted Hinge Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} {B : Base d} {X Y : CMatrix d} {a q t : ℝ}

variable [NeZero d]

end

end MIPStar.Connes.Phase3Obstruction.Aggregate
