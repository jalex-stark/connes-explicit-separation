import Connes.ThermalDistance

/-! THERMAL §3. A smoothness coefficient of 256 at every contraction,
using nine iterations of a bistochastic map. -/
namespace MIPStar.Connes.Thermal

open AltPort Crown
open Weighted (budget budget_zero)
open Cascade (Active Motion)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h n r : ℕ} {G : Fin 9 → UnitaryMatrix d} {q β : ℝ}
    {Φ : CMatrix d →CP CMatrix d}

def Ready (U : Fin h → UnitaryMatrix d) (β : ℝ) : Prop :=
  ∃ F : CMatrix d →CP CMatrix d, F 1 = 1 ∧
    (∀ X, normalizedTrace (F X) = normalizedTrace X) ∧
    FiniteUCPDefectControl U F.toLinearMap ((1/2)^16) β

theorem coefficient : (Real.sqrt ((1/2 : ℝ)^16))⁻¹ = 256 := by
  rw [show (1/2 : ℝ)^16 = (1/256)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num

end
end MIPStar.Connes.Thermal
