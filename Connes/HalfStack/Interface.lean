module

public import Connes.Stack.Column
public import Connes.Remedy.Weak

@[expose] public section
/-!
# The original stacked tuple and its independent spectral correction

The column and the coverage and energy estimates refer to the original
tuple v. The witness of Strong uses another tuple only to obtain the
local scalar gap. All column estimates retain d as denominator.
-/

namespace MIPStar.Connes.HalfStack

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ}

structure Stacked (U : Fin h → UnitaryMatrix d) (γ ε g b : ℝ) (n m : ℕ) where
  Q : Fin n → CMatrix d
  proj : ∀ i, IsStarProjection (Q i)
  sum_rank : (∑ i, (Q i).rank) ≤ 3 * d
  sum_energy : (∑ i, matrixCoordinateEnergy U (Q i)) ≤ ε
  coverage : (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - ∑ i, Q i)⁺).re ≤ 9 * γ
  sum_le : (∑ i, Q i) ≤ γ⁻¹ • (1 : CMatrix d)
  R : Stack.Column U Q m
  dim_le : m ≤ 3*d
  dim_nonzero : NeZero m
  strong : Remedy.Strong R.v g b

end MIPStar.Connes.HalfStack
