import Connes.Phase3Obstruction.FlintShift
import Deprecated.Connes.Phase3Obstruction.CompassMoments

/-! Declarations formerly in `Connes.Phase3Obstruction.FlintShift` that no main theorem uses. -/

/-! Rebalance the two ScaleBound parameters. At length 5600 a
relative shear gap of 1/106 leaves room for the earlier cutoff. -/
namespace MIPStar.Connes.Phase3Obstruction.Flint
open AltPort Crown Heat Thermal
set_option maxHeartbeats 790000
set_option maxRecDepth 12120
variable {d h n s : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d} {q : ℝ}

local notation "M" => matrixLazyMarkov U

omit [NeZero d] [NeZero h] in
theorem Shift.raise {u : ℝ} (g : Shift U q) (hp : 0 ≤ q) (hu : q ≤ u) : Shift U u := by
  intro X hx
  exact (g _ hx).trans (add_le_add le_rfl (pow_le_pow_left₀ hp hu 2))

end MIPStar.Connes.Phase3Obstruction.Flint
