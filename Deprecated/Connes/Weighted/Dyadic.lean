import Connes.Weighted.Dyadic
import Deprecated.Connes.CrownTuned

/-! Declarations formerly in `Connes.Weighted.Dyadic` that no main theorem uses. -/

/-! Bounds relative to the Hilbert–Schmidt norm of the initial projection.
Use exponent arithmetic throughout, including for very small projections. -/

namespace MIPStar.Connes.Weighted

open Crown

noncomputable section

variable {n m k : ℕ} {a b : ℝ}

theorem budget_pos (n : ℕ) (ha : 0 < a) : 0 < budget n a :=
  mul_pos (tiny_pos _) ha

theorem budget_tiny (n : ℕ) : budget n 1 = tiny n := mul_one _

end
end MIPStar.Connes.Weighted
