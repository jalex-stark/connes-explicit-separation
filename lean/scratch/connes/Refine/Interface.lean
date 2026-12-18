module

public import scratch.connes.Cover.Interface
public import scratch.connes.AltPort.MatrixScalarGapPartition
public import scratch.connes.AltPort.MatrixIntertwiningEnergy

/-!
# Interfaces for the sharper finite-dimensional reconstruction

The covering projections and the final comparison use the original
dimension d. The intermediate smoothing estimate is intrinsic to the
stacked dimension. Its two errors are deliberately separate.
-/

@[expose] public section
namespace MIPStar.Connes.Refine

open AltPort
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h m : ℕ}

/-- Family of overlapping projections prior to stacking. -/
structure OverlapCover (U : Fin h → UnitaryMatrix d) (n : ℕ) where
  Q : Fin n → CMatrix d
  proj : ∀ i, IsStarProjection (Q i)
  sum_rank : (∑ i, (Q i).rank) ≤ 3 * d
  sum_energy : (∑ i, matrixCoordinateEnergy U (Q i)) ≤ (1 / 2 : ℝ) ^ 373
  coverage : (normalizedTrace (1 - ∑ i, Q i : CMatrix d)⁺).re ≤ 9 * (1 / 2 : ℝ) ^ 59
  sum_le : (∑ i, Q i) ≤ ((1 / 2 : ℝ) ^ 59)⁻¹ • (1 : CMatrix d)
  expansion : ∀ i (p : CMatrix d), IsStarProjection p → p ≤ Q i →
    2 * p.rank ≤ (Q i).rank →
      (1 / 2 : ℝ) ^ 30 * (normalizedTrace p).re ≤ matrixCoordinateEnergy U p

/-- Smoothing condition on the stacked matrices, normalized at m. -/
def NormalSmooth (W : Fin h → UnitaryMatrix m) : Prop :=
  ∀ X, matrixOpNorm X ≤ 1 → ∃ Y, matrixOpNorm Y ≤ 1 ∧
    hsNorm (X - Y) ≤ 1024 * Real.sqrt (matrixCoordinateEnergy W X) + (1 / 2 : ℝ)^144 ∧
    Real.sqrt (matrixCoordinateEnergy W Y) ≤ (1 / 2 : ℝ)^161

/-- Recovered algebra, with the original trace denominator d. -/
structure Recovered {h m : ℕ} (d : ℕ) (W : Fin (h+h) → UnitaryMatrix m)
    (D : StarSubalgebra ℂ (CMatrix m)) : Prop where
  distance : ∀ X, matrixOpNorm X ≤ 1 → ∃ Z ∈ D, matrixOpNorm Z ≤ 1 ∧
    rectHSNorm d (X - Z) ≤ 1024 * Real.sqrt (matrixIntertwiningEnergy d W W X) + (1/2)^47
  energy : ∀ X ∈ D, matrixOpNorm X ≤ 1 →
    Real.sqrt (matrixIntertwiningEnergy d W W X) ≤ (1/2)^47

end MIPStar.Connes.Refine
