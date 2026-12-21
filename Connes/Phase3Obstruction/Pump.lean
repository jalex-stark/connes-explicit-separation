import Connes.Phase3Obstruction.Fund

/-! The split charge supplies the same heat contracts and cycles.
The estimates follow HingeRoot, HingeStep, and HingeRun. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 230000
set_option maxRecDepth 12000
variable {d n k m h : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}
    {X Z : CMatrix d} {B : Base d} {a q : ℝ}

noncomputable def evaluate (J : Charge d) (X : CMatrix d) : ℝ := J X

end MIPStar.Connes.Phase3Obstruction
