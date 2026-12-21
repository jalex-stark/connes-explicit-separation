import Connes.Phase3Obstruction.Panel

/-!
A smaller positive charge for the five lamp averages. Keep the separate
errors through the last summation, instead of replacing each panel by
the entire lamp cost. The 10 off-diagonal and 5 diagonal terms below
are the ones used by FiveSharp/Five.lean. The local estimates are from
Accel/LampMean.lean and Accel/MeanTransfer.lean.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid Weighted FiveSharp Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
noncomputable section

variable {d : ℕ} {X : CMatrix d} (B : Base d)

def lampPrice : CMatrix d →ₗ[ℝ] ℝ :=
  (1/256:ℝ) • off (panel B) + (3/512:ℝ) • diag (panel B)

end
end MIPStar.Connes.Phase3Obstruction
