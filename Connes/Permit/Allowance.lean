import Connes.Permit.Linear
import Connes.SixRepair.Rate
import Connes.Layered.Exclusion
import Connes.Layered.Dilute
import Connes.Pulse.Family
import Connes.Pulse.Rounding
import Connes.Survey.Candidate
import Connes.FineCut.Coarea
import Connes.Refine.Interface
import Connes.FineCut.Schedule
import Connes.GyzInterface

/-!
# A single test for both compression and local energy

Only excess movement has to be excluded from the domain R.
Charge the image energy test on R y R by its positive density.
The half cut is at most twice its input in operator order.
-/
namespace MIPStar.Connes.Permit

open AltPort Refine
open Layered (dilute)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {v η ρ : ℝ}
variable {c : Channel U v} {R A y : CMatrix d}

/-- A domain and a positive marker. The marker is allowed to have norm above one. -/
structure Allowance (d : ℕ) (ρ : ℝ) where
  R : CMatrix d
  B : CMatrix d
  credit : CMatrix d → Prop
  proj : IsStarProjection R
  pos : 0 ≤ B
  small : (normalizedTrace B).re ≤ ρ
  compress : ∀ y, IsStarProjection y →
    (normalizedTrace (B*y)).re ≤ (1/2:ℝ)^32 * (normalizedTrace y).re →
    (normalizedTrace ((1-R)*y)).re ≤ (1/2:ℝ)^32 * (normalizedTrace y).re ∧
      credit (matrixHalfProjection (R*y*R))

def Quality (U : Fin h → UnitaryMatrix d) (η ρ : ℝ) : Prop :=
  ∃ a : Allowance d ρ, ∀ p : CMatrix d, IsStarProjection p → p ≠ 0 → p ≤ a.R →
    a.credit p → matrixCoordinateEnergy U p ≤ Cover.kappa * (normalizedTrace p).re / 64 →
    ∃ F, MatrixProjectionImprovement U Cover.kappa η p F

end MIPStar.Connes.Permit
