module

public import Connes.TightCharge.Allowance

@[expose] public section
/-!
The marker dominates the rejected subspace. This extra information
lets the trial spend its budget on either leakage or energy.
-/
namespace MIPStar.Connes.JointTest

open ThomGame.Analysis Refine
open Permit (Allowance)
open Layered (dilute)
open TightCharge (combined combined_pos combined_mass combined_test repair_good)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {v η ρ : ℝ}
variable {c : Channel U v}

def Approved (U : Fin h → UnitaryMatrix d) (η ρ : ℝ) : Prop :=
  ∃ a : Allowance d ρ, 1-a.R ≤ a.B ∧
    ∀ p : CMatrix d, IsStarProjection p → p ≠ 0 → p ≤ a.R →
      a.credit p → matrixCoordinateEnergy U p ≤ Cover.kappa * (normalizedTrace p).re / 64 →
      ∃ F, MatrixProjectionImprovement U Cover.kappa η p F

-- The same construction as TightCharge.quality, retaining the order bound.
theorem quality [NeZero d] [NeZero h] (f : Pulse.Profile c) (hv : 0 < v) (hu : (1/2)^90 ≤ η) :
    Approved (dilute U) η ((9/64)*v^2/η) := by
  have h : 0 < η := lt_of_lt_of_le (by norm_num) hu
  obtain ⟨R,hr,hb,hd⟩ := TightCharge.exclude f h
  obtain ⟨A,ha,ht,hE⟩ := TightCharge.marker c hv
  refine ⟨⟨R,combined η R A,fun p => (normalizedTrace (A*p)).re ≤
    (1/2:ℝ)^22 * (η * (normalizedTrace p).re),hr,combined_pos h hr ha,
    combined_mass h hr ha hb ht,fun _ => combined_test h hr ha⟩,?_,?_⟩
  · exact le_add_of_nonneg_right (smul_nonneg (by positivity : 0 ≤ 1/(480*η))
      (FineCut.sandwich_pos hr ha))
  intro p hp hn hle hcost he
  exact repair_good f hp hu ⟨hd p hp hn hle,fun q hq hl => (hE p q hp hq hl).trans hcost⟩ he

end MIPStar.Connes.JointTest
