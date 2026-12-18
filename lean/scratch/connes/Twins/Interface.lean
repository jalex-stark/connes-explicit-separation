import scratch.connes.AltPort.MatrixIntertwiningEnergy
import scratch.connes.AltPort.MatrixOperatorBounds

/-! FINITE2 §5, condition (16). In Smooth, the ambient dimension m of
the edited coordinates and the original normalization d are independent. -/

namespace MIPStar.Connes.Twins

open AltPort
open scoped Matrix.Norms.L2Operator

variable {m h : ℕ}

/-- Condition (16) with original normalization, for each contraction separately. -/
def Smooth (d : ℕ) (W : Fin h → UnitaryMatrix m) : Prop :=
  ∀ X, matrixOpNorm X ≤ 1 → ∃ Y, matrixOpNorm Y ≤ 1 ∧
    rectHSNorm d (X - Y) ≤ 1024 * Real.sqrt (matrixIntertwiningEnergy d W W X) +
      (1 / 2 : ℝ)^316 ∧
    Real.sqrt (matrixIntertwiningEnergy d W W Y) ≤ (1 / 2 : ℝ)^316

/-- The intrinsic version on m-dimensional matrices. -/
def NormalSmooth (W : Fin h → UnitaryMatrix m) : Prop :=
  ∀ X, matrixOpNorm X ≤ 1 → ∃ Y, matrixOpNorm Y ≤ 1 ∧
    hsNorm (X - Y) ≤ 1024 * Real.sqrt (matrixCoordinateEnergy W X) + (1 / 2 : ℝ)^315 ∧
    Real.sqrt (matrixCoordinateEnergy W Y) ≤ (1 / 2 : ℝ)^315

end MIPStar.Connes.Twins
