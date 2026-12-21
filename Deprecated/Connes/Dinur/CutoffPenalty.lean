import Deprecated.Connes.Dinur.CutoffPenaltyBase
import Deprecated.Connes.Dinur.CutoffSlope

/-! Declarations formerly in `Connes.Dinur.CutoffPenalty` that no main theorem uses. -/

/-! The three scalar polynomial tests at exponent 74/5, for both geometries.
No off-line calculation is trusted for the polynomial coefficients. -/
namespace MIPStar.Connes.Dinur.CutoffSlope
open Set
noncomputable section
set_option maxHeartbeats 2600000

-- Bernstein expansions on each entire interval.

theorem multipliers :
    base ≤ 16538775615242233101/10877325369165865324/0.98 ∧
    base ≤ 11408147520283425429/7436082106162846040/0.98 := by
  norm_num [base]

end
end MIPStar.Connes.Dinur.CutoffSlope
