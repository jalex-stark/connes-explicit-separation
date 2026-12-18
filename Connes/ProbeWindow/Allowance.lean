module

public import Connes.ProbeWindow.Repair
public import Connes.TightCharge.Allowance

@[expose] public section
/-!
The marker dominates the rejected subspace. This extra information
lets the trial spend its budget on either leakage or energy.
-/
namespace MIPStar.Connes.ProbeWindow

open ThomGame.Analysis Refine
open Permit (Allowance)
open Layered (dilute)
open TightCharge (combined combined_pos combined_mass combined_test)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {v η ρ : ℝ}
variable {c : Channel U v}

def Approved (U : Fin h → UnitaryMatrix d) (η ρ : ℝ) : Prop :=
  ∃ a : Allowance d ρ, 1-a.R ≤ a.B ∧
    ∀ p : CMatrix d, IsStarProjection p → p ≠ 0 → p ≤ a.R →
      a.credit p → matrixCoordinateEnergy U p ≤ (1/2)^27 * (normalizedTrace p).re →
      ∃ F, Correct U η p F

-- The same construction as TightCharge.quality, retaining the order bound.

end MIPStar.Connes.ProbeWindow
