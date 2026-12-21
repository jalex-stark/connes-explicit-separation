import Connes.Phase3Obstruction.Start

/-!
The schedule keeps integer multiples of a single unit budget,
including after each recut. Hinge.Account.run allows that change
of scale because the starting norm is bounded at the new scale.
Compare HingeSchedule.lean for the dyadic schedule.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {d n : ℕ} [NeZero d] {B : Base d} {P Q : CMatrix d}
variable {r k e q l j z f w b : ℕ}

theorem scalarBound {a : ℝ} (ha : 0 ≤ a) (hk : k ≤ r) (he : e ≤ 2^(r-k)) :
    e * budget r a ≤ budget k a := by
  apply budget_scale (m:=r-k) ha _ (by omega)
  exact_mod_cast he

end MIPStar.Connes.Phase3Obstruction
