import Connes.Phase3Obstruction.Arcs
import Connes.SkewHeat

/-!
Keep the translation cost as a function of the power in SkewWalk
and SkewMeasure. Taking the mean first saves a factor on both
axes of the finite grid, uniformly in the section point.
-/
namespace MIPStar.Connes.Phase3Obstruction
open Crown Crown.Grid ConnesSeven AltPort Residue Finset
open Skew (account spread)
noncomputable section
set_option maxHeartbeats 600000
variable {d : ℕ} {a b x y : UnitaryMatrix d} {X : CMatrix d} {δ : ℝ}

def feeX (n : F) := 198 * arc n + 470
def feeY (n : F) := 74 * arc n + 74

end
end MIPStar.Connes.Phase3Obstruction
