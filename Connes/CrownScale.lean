import Connes.CrownHeat

/-! Relative smoothing. Explicit constants for one block are kept
apart from the operator calculation. -/
namespace MIPStar.Connes.Crown

open AltPort
noncomputable section

variable {d h : ℕ}

theorem disp_le_sqrt [NeZero h] (U : Fin h → UnitaryMatrix d) (X : CMatrix d)
    (i : Fin h) {k : ℝ} (hk : 0 ≤ k) (hc : 4*(h : ℝ) ≤ k^2) :
    disp (U i) X ≤ k * Real.sqrt (cost U X) := by
  apply (sq_le_sq₀ (disp_pos _ _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (cost_pos _ _)]
  exact (cost_single U X i).trans (mul_le_mul_of_nonneg_right hc (cost_pos _ _))

end
end MIPStar.Connes.Crown
