module

public import Connes.GyzInterface

/-!
# Local corrections and spectral tests

All matrices have the same ambient dimension. The traces and energies
are normalized by this dimension. Zero summands are permitted.
-/

@[expose] public section
namespace MIPStar.Connes.Remedy

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {m n l h : ℕ}

/-- A tuple that detects the positive defect D in every positive
half-rank test and costs little energy on operator contractions. -/
structure Reset (E D : Fin n → CMatrix m) (R : Fin l → UnitaryMatrix m) : Prop where
  reducing : ∀ i j, Commute (E i) (R j).val
  cost : ∀ X, matrixOpNorm X ≤ 1 →
    matrixCoordinateEnergy R X ≤ 4 * ∑ i, (normalizedTrace (D i)).re
  control : ∀ i (X : CMatrix m), 0 ≤ X → E i * X = X → 2 * X.rank ≤ (E i).rank →
    (normalizedTrace (D i * (X * X))).re ≤ 64 * matrixCoordinateEnergy R X

/-- A lower bound on every positive half-rank test. -/
def HalfGap (E : Fin n → CMatrix m) (v : Fin h → UnitaryMatrix m) (g : ℝ) : Prop :=
  ∀ i (X : CMatrix m), 0 ≤ X → E i * X = X → 2 * X.rank ≤ (E i).rank →
    g * hsNorm X ^ 2 ≤ matrixCoordinateEnergy v X

end MIPStar.Connes.Remedy
