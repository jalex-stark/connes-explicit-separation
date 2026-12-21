import Connes.Twins.Interface
import Connes.Stack.Final

/-! FINITE2 §5. Conversion between the two normalizations of condition
(16) using the actual trace coverage of the stacked partial isometry. -/

namespace MIPStar.Connes.Twins

open AltPort Matrix Stack Cover
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m n h : ℕ} [NeZero d]

set_option exponentiation.threshold 1024

theorem scale_hs (d : ℕ) [NeZero d] [NeZero m] (X : CMatrix m) :
    Real.sqrt d * rectHSNorm d X = Real.sqrt m * hsNorm X := by
  have he := congrArg Real.sqrt (scale_norm d m X)
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (rectHSNorm_nonneg _ _), Real.sqrt_sq (rectHSNorm_nonneg _ _)] at he
  exact he

theorem scale_root (d : ℕ) [NeZero d] [NeZero m] (W : Fin h → UnitaryMatrix m) (X : CMatrix m) :
    Real.sqrt d * Real.sqrt (matrixIntertwiningEnergy d W W X) =
      Real.sqrt m * Real.sqrt (matrixCoordinateEnergy W X) := by
  have he := congrArg Real.sqrt (scale_energy d m W W X)
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)] at he
  exact he

end MIPStar.Connes.Twins
