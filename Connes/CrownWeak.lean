import Connes.CrownCompare
import GaoYuZhi.Interface

/-! FINITE2 §2. Compatibility with the finite input to the GYZ heat construction. -/
namespace MIPStar.Connes.Crown

open AltPort
noncomputable section
variable {d h : ℕ}

/-- The displacement convention for the lazy channel agrees definitionally
after replacing each norm of a conjugation difference by a commutator. -/
theorem cost_egy (U : Fin h → UnitaryMatrix d) (X : CMatrix d) :
    cost U X = matrixCoordinateEnergy U X := by
  simp only [cost, disp_eq, matrixCoordinateEnergy]

end
end MIPStar.Connes.Crown
