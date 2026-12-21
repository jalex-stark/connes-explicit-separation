import Connes.Survey.Candidate
import Connes.FineCut.Coarea
import Connes.Refine.Interface
import Connes.FineCut.Schedule
import Connes.GyzInterface

/-! Scalar parameters for the half-level cover. The terminal test and the
variance test both allow η proportional to γ². -/
namespace MIPStar.Connes.Wide

/-- Wider trial cuts allow a larger resolvent scale. -/
noncomputable def lam (γ : ℝ) := γ*(1/2)^13

namespace Schedule

end Schedule
end MIPStar.Connes.Wide
