import Connes.Phase3Obstruction.ModelRate

/-! Evaluate the new panel and shear prices as in CentralRate. -/
namespace MIPStar.Connes.Phase3Obstruction.Model
open Central.Exchange (Combo combo)
open AltPort Crown Weighted Hinge Accel FiveSharp Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 580000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} [NeZero d] {X D : CMatrix d} {B : Base d} {ε L θ : ℝ}

def reduced (n k : ℕ) : ℝ := (101/100*k+1:ℝ)*(122*((n:ℝ)+1)+2)*4+202*14^2

end
end MIPStar.Connes.Phase3Obstruction.Model
