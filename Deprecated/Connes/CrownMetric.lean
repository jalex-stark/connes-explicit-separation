import Connes.CrownMetric
import Deprecated.Connes.AltMarkov
import Deprecated.Connes.CrownSpec

/-! Declarations formerly in `Connes.CrownMetric` that no main theorem uses. -/

/-! SQUARES §5, FINITE2 §1. The group metric in both conversions is the unsquared
normalized Hilbert–Schmidt norm. This file also identifies the GYZ and scratch norms. -/

namespace MIPStar.Connes.Crown

open ConnesSeven ConnesRound ConnesALT AltPort Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section
variable {d : ℕ} {x y z v w : UnitaryMatrix d} {α β : ℝ}

namespace Near

theorem one_of_mul_inv : Near α (x*y⁻¹) 1 ↔ Near α x y := by
  rw [Near, Near, unitaryDist_eq_length x y]
  rfl

end Near

end
end MIPStar.Connes.Crown
