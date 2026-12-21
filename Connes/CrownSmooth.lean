import Connes.CrownHeat

/-! FINITE2 (3). Complete both finite smoothing arguments. No hypothesis
about existence or correctness of a sum of squares is used in this file. -/

namespace MIPStar.Connes.Crown

open AltPort Finset RootSOS
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d : ℕ}

/-- Composition on finite amplifications, as in GYZ FiniteUCPSandwich. -/
def applyAfter (f g : CMatrix d →CP CMatrix d) : CMatrix d →CP CMatrix d where
  toLinearMap := f.toLinearMap.comp g.toLinearMap
  map_cstarMatrix_nonneg' := by
    intro k X hx
    change 0 ≤ (X.map g.toLinearMap).map f.toLinearMap
    exact f.map_cstarMatrix_nonneg' k _ (g.map_cstarMatrix_nonneg' k X hx)

namespace Base

variable {δ s β : ℝ} {n : ℕ} {B : Base d} {X : CMatrix d}

/-- Composite of the shear heat channel, rotation twirl and positive heat channel. -/
def smooth (B : Base d) (n : ℕ) : CMatrix d →CP CMatrix d :=
  applyAfter (matrixMarkovPowerCP B.powers n)
    (applyAfter (rotateCP B.r) (matrixMarkovPowerCP B.shears n))

theorem smooth_eq (B : Base d) (n : ℕ) (X : CMatrix d) :
    B.smooth n X = heat B.powers n (B.middle n X) := rfl

variable [NeZero d]

end Base
end
end MIPStar.Connes.Crown
