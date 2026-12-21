import Connes.CrownSmooth

/-! FINITE2 (3) and (22). Input and output for one application of the finite
internality argument. Our distances allow the extra factor two used by GYZ. -/
namespace MIPStar.Connes.Crown

open AltPort RootSOS
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h n : ℕ} {β δ s : ℝ}

/-- Existence of a unital trace-preserving completely positive smoother. -/
def Ready (U : Fin h → UnitaryMatrix d) (β : ℝ) : Prop :=
  ∃ Φ : CMatrix d →CP CMatrix d, Φ 1 = 1 ∧
    (∀ X, normalizedTrace (Φ X) = normalizedTrace X) ∧
    FiniteUCPDefectControl U Φ.toLinearMap ((1/2)^20) β

namespace Base.Inputs

variable [NeZero d] {B : Base d} (g : B.Inputs δ)
include g

end Base.Inputs

end
end MIPStar.Connes.Crown
