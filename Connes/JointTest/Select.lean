import Connes.JointTest.Candidate
import Connes.CommonCut.Excess
import Connes.FaceTest.Distance
import Connes.CommonCut.Reserve
import Connes.TallGap.Stacked
import Connes.Pulse.Pair

/-! Retain both exclusions for the same minimal projections. -/
namespace MIPStar.Connes.JointTest

open AltPort
open Wide (outside family)
open CommonCut (Schedule Route terminal_bound)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {γ β ν η ρ : ℝ}

def Joint {sch : Schedule γ β ν η ρ} (a : Route sch U n) : Prop :=
  ∀ i : Fin n, ∀ y, IsStarProjection y → 0 < (normalizedTrace y).re →
    (normalizedTrace y).re ≤ 59/64 * (normalizedTrace (a.F i)).re →
    (normalizedTrace (a.B*y)).re ≤ (1/2:ℝ)^32 * (normalizedTrace y).re →
    (normalizedTrace (outside (Cover.state 0 a.F i)*y)).re ≤ 1/16 * (normalizedTrace y).re →
    matrixCoordinateEnergy U y / 4 + (normalizedTrace (a.B*y)).re ≤
      (1/2:ℝ)^32 * (normalizedTrace y).re → False

end MIPStar.Connes.JointTest
