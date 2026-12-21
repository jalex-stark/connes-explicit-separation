import Connes.Phase3Obstruction.AngleSum

/-!
Charge the off-diagonal panels, the five direct order tests and
three central tests. Evaluated on a positive contraction this
controls the pointwise gap of the five lamp averages.
-/
namespace MIPStar.Connes.Phase3Obstruction.Central
open AltPort Crown Crown.Grid Weighted FiveSharp Accel ConnesSeven Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
variable {d : ℕ} {X : CMatrix d} (B : Base d)

def centerTest (a b : Fin 5) : Charge d := price (ck (B.H a) (B.H b)) 1
def axisTest (a : Fin 5) : Charge d := price ((B.H a)^19) 1

theorem axesPos (hp : 0 ≤ X) : 0 ≤ axes (fun i => axisTest B i X) := by
  unfold axes axisTest
  repeat' first | exact price_nonneg _ _ hp | apply add_nonneg

theorem cornersPos (hp : 0 ≤ X) : 0 ≤ corners (fun i j => centerTest B i j X) := by
  unfold corners centerTest
  repeat' first | exact price_nonneg _ _ hp | apply add_nonneg

end
end MIPStar.Connes.Phase3Obstruction.Central
