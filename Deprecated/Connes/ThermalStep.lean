import Connes.ThermalStep
import Deprecated.Connes.CascadeIterate
import Deprecated.Connes.ShearSharp.Final
import Deprecated.Connes.SixChannel

/-! Declarations formerly in `Connes.ThermalStep` that no main theorem uses. -/

/-! THERMAL §1. A one-step inequality with both squared defects.
The contraction obtained after any number of lazy steps is firm. -/
namespace MIPStar.Connes.Thermal

open AltPort Crown

variable {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d)

local notation "M" => matrixLazyMarkov U

theorem displacement (n : ℕ) (X : CMatrix d) :
    hsNorm (X - heat U n X)^2 ≤ hsNorm X^2 - hsNorm (heat U n X)^2 := by
  have k := firm_power U n X
  rw [← metric_self (X - heat U n X), Form.sub, Form.sub', Form.sub',
    (metric d).flip (heat U n X) X,metric_self,metric_self]
  linarith only [k]

#print axioms displacement
end MIPStar.Connes.Thermal
