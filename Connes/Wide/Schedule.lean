module

public import Connes.Survey.Candidate
public import Connes.FineCut.Coarea
public import Connes.Refine.Interface
public import Connes.FineCut.Schedule
public import Connes.GyzInterface

@[expose] public section
/-! Scalar parameters for the half-level cover. The terminal test and the
variance test both allow η proportional to γ². -/
namespace MIPStar.Connes.Wide

/-- Wider trial cuts allow a larger resolvent scale. -/
noncomputable def lam (γ : ℝ) := γ*(1/2)^13
noncomputable def width : ℝ := (1/2)^11
noncomputable def firstCost (γ β : ℝ) := 2^11 * (γ⁻¹ * β)

theorem width_pos : 0 < width := by norm_num [width]
theorem edge : 0 < 1 - 2*width := by norm_num [width]

namespace Schedule

end Schedule
end MIPStar.Connes.Wide
