module

public import Connes.Remedy.Interface

/-! A local weak bound with a positive matrix measuring the defect. -/

@[expose] public section
namespace MIPStar.Connes.Remedy

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {m n h : ℕ}

/-- The defects may be chosen independently in the orthogonal corners. -/
structure Weak (E : Fin n → CMatrix m) (v : Fin h → UnitaryMatrix m) (g b : ℝ) where
  D : Fin n → CMatrix m
  nonneg : ∀ i, 0 ≤ D i
  bound : ∀ i, D i ≤ E i
  mass : (∑ i, (normalizedTrace (D i)).re) ≤ b
  test : ∀ i (X : CMatrix m), 0 ≤ X → E i * X = X → 2 * X.rank ≤ (E i).rank →
    g * hsNorm X ^ 2 ≤ 8 * (matrixCoordinateEnergy v X +
      (normalizedTrace (D i * (X * X))).re)

/-- A genuine scalar gap on a nearby averaging family. -/
structure Strong (v : Fin h → UnitaryMatrix m) (g b : ℝ) where
  l : ℕ
  pos : NeZero l
  W : Fin l → UnitaryMatrix m
  partition : MatrixScalarGapPartition W g
  nonzero : ∀ i, partition.E i ≠ 0
  size : partition.n ≤ m
  lower : ∀ X, matrixCoordinateEnergy v X ≤ 2 * matrixCoordinateEnergy W X
  upper : ∀ X, matrixOpNorm X ≤ 1 →
    2 * matrixCoordinateEnergy W X ≤ matrixCoordinateEnergy v X + 4*b

end MIPStar.Connes.Remedy
