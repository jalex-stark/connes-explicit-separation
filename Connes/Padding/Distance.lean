import Connes.MatrixSupport.Trace
import Connes.Padding.Metric
import Connes.GyzInterface

/-! Lift the physical approximation and project to a contraction
without increasing its error. -/
namespace MIPStar.Connes.Padding
open MIPStar.Connes.MatrixSupport

open Matrix AltPort Bands Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

omit [NeZero m] in
theorem nearest {n : ℕ} [NeZero n] (S : StarSubalgebra ℂ (CMatrix n))
    (X Y : CMatrix n) (hy : Y ∈ S) :
    rectHSNorm m (X-matrixTraceProjection S X) ≤ rectHSNorm m (X-Y) := by
  have h := matrixTraceProjection_defect_hsNorm_le S (X-Y)
  rw [map_sub,matrixTraceProjection_eq_self S Y hy,sub_sub_sub_cancel_right] at h
  rw [Move.scale_norm (d := n),Move.scale_norm (d := n) m (X-Y),
    rectHSNorm_eq_hsNorm,rectHSNorm_eq_hsNorm]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

end
end MIPStar.Connes.Padding
