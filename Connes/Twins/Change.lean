import Connes.Twins.Product
import Connes.Stack.Column
import Connes.Cover.Interface
import Connes.GyzInterface
import Connes.Stack.Edit

/-! FINITE2 §5. Treat the change of tuple as an intertwining problem
with the identity as the map. This preserves the coefficient one on
the square root of the input energy. -/

namespace MIPStar.Connes.Twins

open AltPort Matrix Stack Cover
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m n h : ℕ} {U : Fin h → UnitaryMatrix d} {C : OverlapCover U n}

set_option exponentiation.threshold 1024

theorem change_energy (r : ℕ) (u v : Fin h → UnitaryMatrix m)
    {X : CMatrix m} (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (matrixIntertwiningEnergy r v v X) ≤
      Real.sqrt (matrixIntertwiningEnergy r u u X) +
        2 * Real.sqrt (matrixIntertwiningEnergy r u v 1) := by
  have hn : ‖(1 : CMatrix m)‖ ≤ 1 := matrixOpNorm_one_le
  have he := energy_sandwich r u v hn (show ‖X‖ ≤ 1 from hx)
  simpa only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using he

end MIPStar.Connes.Twins
