module

public import Connes.ThermalReady

@[expose] public section
/-! THERMAL §6. The stronger channel controls displacement pairings
on arbitrary matrices, with no additive term. -/
namespace MIPStar.Connes.Thermal

open ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ}

def Paired (U : Fin h → UnitaryMatrix d) (β : ℝ) : Prop :=
  ∃ F : CMatrix d →CP CMatrix d, F 1 = 1 ∧
    (∀ X, normalizedTrace (F X) = normalizedTrace X) ∧
    FiniteUCPDefectControl U F.toLinearMap ((1/2)^16) β ∧
    ∀ X : CMatrix d, (normalizedTrace (star X * (X - F X))).re ≤
      2^33 * matrixCoordinateEnergy U X

theorem Paired.ready {U : Fin h → UnitaryMatrix d} {β : ℝ} (a : Paired U β) : Ready U β := by
  obtain ⟨F,h1,ht,hc,_⟩ := a
  exact ⟨F,h1,ht,hc⟩

end MIPStar.Connes.Thermal
