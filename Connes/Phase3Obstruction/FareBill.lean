import Connes.Phase3Obstruction.FareInvoice

/-! Evaluate the reserve on the initial input. The additional endpoint
and order charges use AggregateRate's pointwise estimates again. -/
namespace MIPStar.Connes.Phase3Obstruction.Fare
open Credit (localChecks checksEq)
open Model (reduced)
open Brisk (extra extraRate reserve reserveStep first last sumEq lastPos rateTip)
open AltPort Crown Weighted Hinge Accel FiveSharp Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 680000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} [NeZero d] {X D : CMatrix d} {B : Base d} {ε L θ : ℝ}

def fullRate (n k : ℕ) := netNode n k + 2/9 * extra n k

end
end MIPStar.Connes.Phase3Obstruction.Fare
