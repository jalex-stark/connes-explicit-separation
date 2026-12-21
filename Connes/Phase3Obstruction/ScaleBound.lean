import Connes.RootSOS.Balance
import Connes.RootSOS.Join
import Connes.RootSOS.Table
import Connes.ShearSharp.Transport
import Connes.ShearSharp.Final
import Connes.SkewShears
import Connes.Phase3Obstruction.SteepBound
import Connes.Phase3Obstruction.Heat31
import Connes.Phase3Obstruction.FlexLines
import Connes.ATCutMass.Channel
import Connes.ATCutMassFit.SixBudget
import Connes.Phase3Obstruction.TangentAxis
import Connes.Phase3Obstruction.FareTriple

/-! Apply the SteepBound argument at the improved relative shear gap. -/
namespace MIPStar.Connes.Phase3Obstruction.Scale
open AltPort Crown Heat Thermal
set_option maxHeartbeats 790000
set_option maxRecDepth 12000
variable {d h n s : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d} {q : ℝ}
def Shift (U : Fin h → UnitaryMatrix d) (q : ℝ) :=
  ∀ X, matrixOpNorm X ≤ 1 → 1/100 * cost U X ≤ hsNorm (X-matrixLazyMarkov U X)^2 + q^2

local notation "M" => matrixLazyMarkov U

end MIPStar.Connes.Phase3Obstruction.Scale
