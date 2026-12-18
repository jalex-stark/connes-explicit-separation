module

public import scratch.connes.AltPort.MatrixMarkovPoincare
public import scratch.connes.AltPort.MatrixPositivePartTrace
public import scratch.connes.AltPort.FiniteUCPDefect
public import scratch.connes.AltPort.MatrixCPCompat

/-!
# Overlapping projections for FINITE2, equations (12) and (13)

All matrices act on the original space of dimension d. Both normalizedTrace
and matrixCoordinateEnergy use d. The projections may overlap and may vanish.
The expansion bound applies to each tested subprojection individually.
-/

@[expose] public section
namespace MIPStar.Connes.Cover

open MIPStar.Connes.AltPort
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ}

/-- The estimates on the overlapping family needed for stacking and pruning. -/
structure OverlapCover (U : Fin h → UnitaryMatrix d) (n : ℕ) where
  Q : Fin n → CMatrix d
  proj : ∀ i, IsStarProjection (Q i)
  sum_rank : (∑ i, (Q i).rank) ≤ 3 * d
  sum_energy : (∑ i, matrixCoordinateEnergy U (Q i)) ≤ (1 / 2 : ℝ) ^ 721
  coverage : (normalizedTrace (1 - ∑ i, Q i : CMatrix d)⁺).re ≤ 9 * (1 / 2 : ℝ) ^ 140
  sum_le : (∑ i, Q i) ≤ ((1 / 2 : ℝ) ^ 140)⁻¹ • (1 : CMatrix d)
  expansion : ∀ i (p : CMatrix d), IsStarProjection p → p ≤ Q i →
    2 * p.rank ≤ (Q i).rank →
      (1 / 2 : ℝ) ^ 30 * (normalizedTrace p).re ≤ matrixCoordinateEnergy U p

end MIPStar.Connes.Cover
