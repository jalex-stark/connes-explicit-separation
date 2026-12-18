module

public import Connes.ThermalPotential

@[expose] public section
/-! HEAT §7. At power 2^14, the pairing inequality on arbitrary
matrices costs seven fewer bits. -/
namespace MIPStar.Connes.Heat

open ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ}

def Paired (U : Fin h → UnitaryMatrix d) (β : ℝ) : Prop :=
  ∃ F : CMatrix d →CP CMatrix d, F 1 = 1 ∧
    (∀ X, normalizedTrace (F X) = normalizedTrace X) ∧
    FiniteUCPDefectControl U F.toLinearMap ((1/2)^16) β ∧
    ∀ X : CMatrix d, (normalizedTrace (star X * (X - F X))).re ≤
      2^26 * matrixCoordinateEnergy U X

theorem Paired.ready {U : Fin h → UnitaryMatrix d} {β : ℝ} (a : Paired U β) : Thermal.Ready U β := by
  obtain ⟨F,h1,ht,hc,_⟩ := a
  exact ⟨F,h1,ht,hc⟩

end MIPStar.Connes.Heat
