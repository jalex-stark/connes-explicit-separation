import Connes.Weighted.Itinerary
import Connes.Weighted.Pick
import Connes.Cut.Telescope
import Connes.Cut.Common

/-! Convert the norm-one rectangular input to a right weight with
normalized Hilbert–Schmidt norm one. -/
namespace MIPStar.Connes.Weighted
open AltPort Crown Matrix FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section
variable {d k : ℕ} [NeZero d]

def weight (T : Matrix (Fin d) (Fin k) ℂ) :=
  Real.sqrt d • matrixRectAbs Tᴴ

omit [NeZero d] in
theorem weight_self (T : Matrix (Fin d) (Fin k) ℂ) : IsSelfAdjoint (weight T) := by
  rw [weight, IsSelfAdjoint, star_smul, star_trivial,
    (matrixRectAbs_isHermitian Tᴴ).isSelfAdjoint.star_eq]

theorem scale_raw (A : CMatrix d) : hsNorm (Real.sqrt d • A) = rectHSNorm 1 A := by
  rw [hs_scale, abs_of_nonneg (Real.sqrt_nonneg _), raw_hs]

theorem weight_unit (T : Matrix (Fin d) (Fin k) ℂ) (hT : rectHSNorm 1 T = 1) :
    hsNorm (weight T) = 1 := by
  rw [weight, scale_raw, rectHSNorm_rectAbs, rectHSNorm_conjTranspose, hT]

theorem weight_test (T : Matrix (Fin d) (Fin k) ℂ) (Z : CMatrix d) :
    hsNorm (Z * weight T) = rectHSNorm 1 (Z * T) := by
  rw [weight, mul_smul_comm, scale_raw, Cut.weighted_norm]

theorem weight_move (T : Matrix (Fin d) (Fin k) ℂ)
    (u : UnitaryMatrix d) (v : UnitaryMatrix k) :
    disp u (weight T) ≤ 2 * rectHSNorm 1 (u.val*T - T*v.val) := by
  rw [disp_eq, hsNorm_sub_comm, weight, smul_mul_assoc, mul_smul_comm, ← smul_sub, scale_raw]
  exact (Cut.weighted_comm T u v).trans (mul_le_mul_of_nonneg_right
    (by rw [Real.sqrt_le_iff]; norm_num) (rectHSNorm_nonneg _ _))

end
end MIPStar.Connes.Weighted
