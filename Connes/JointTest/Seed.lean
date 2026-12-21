import Connes.JointTest.Distance
import Connes.CommonCut.Reserve
import Connes.TallGap.Stacked
import Connes.Pulse.Pair

/-! Strengthen the initial family while retaining the original obstruction. -/
namespace MIPStar.Connes.JointTest

open AltPort
open CommonCut (Reserve Schedule first obstruction)
open HalfStack (Stacked)
open Refine (Channel)

open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}
variable {γ β ν η ρ : ℝ} {c : Channel U β}

def Repels (s : Aperture.Seed c n γ ν) : Prop :=
  ∀ i (X Y p : CMatrix d), IsStarProjection p →
    (normalizedTrace p).re ≤ 17/32 * (normalizedTrace (s.Q i)).re →
    IsSelfAdjoint X → p*X = X → 0 ≤ Y → Y ≤ s.Q i → hsNorm Y ≤ hsNorm X →
    3/10 * hsNorm X^2 ≤ hsNorm (X-c.symm Y)^2 + 2^54 * matrixCoordinateEnergy U (c.symm Y)

variable [NeZero d] [NeZero h]

end MIPStar.Connes.JointTest
