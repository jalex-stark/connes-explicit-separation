import Connes.TightCharge.Allowance
import Deprecated.Connes.Permit.Allowance

/-! Declarations formerly in `Connes.TightCharge.Allowance` that no main theorem uses. -/

/-!
# A single test for both compression and local energy

Only excess movement has to be excluded from the domain R.
Charge the image energy test on R y R by its positive density.
The half cut is at most twice its input in operator order.
-/
namespace MIPStar.Connes.TightCharge

open AltPort Refine
open Layered (dilute)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {v η ρ : ℝ}
variable {c : Channel U v} {R A y : CMatrix d}

open Permit (Quality)

theorem quality [NeZero d] [NeZero h] (f : Pulse.Profile c) (hv : 0 < v) (hu : (1/2)^90 ≤ η) :
    Quality (dilute U) η ((9/64)*v^2/η) := by
  have h : 0 < η := lt_of_lt_of_le (by norm_num) hu
  obtain ⟨R,hr,hb,hd⟩ := exclude f h
  obtain ⟨A,ha,ht,hE⟩ := marker c hv
  refine ⟨⟨R,combined η R A,fun p => (normalizedTrace (A*p)).re ≤
    (1/2:ℝ)^22 * (η * (normalizedTrace p).re),hr,combined_pos h hr ha,
    combined_mass h hr ha hb ht,fun _ => combined_test h hr ha⟩,?_⟩
  intro p hp hn hle hcost he
  exact repair_good f hp hu ⟨hd p hp hn hle,fun q hq hl => (hE p q hp hq hl).trans hcost⟩ he

end MIPStar.Connes.TightCharge
