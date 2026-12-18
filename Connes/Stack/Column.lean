module

public import Connes.GyzInterface

@[expose] public section
/-! FINITE2 §4. The direct sum of the ranges of an arbitrary finite family
of projections, before its spectral cut or pruning. The ambient matrix size d
is retained as the normalizing parameter in all rectangular inequalities. -/

namespace MIPStar.Connes.Stack

open ThomGame.Analysis Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d h n : ℕ}

/-- Simultaneous inclusion maps into the original space. Each J i vanishes
outside E i. The projections Q i may overlap or vanish. -/
structure Column (U : Fin h → UnitaryMatrix d) (Q : Fin n → CMatrix d) (m : ℕ) where
  size : m = ∑ i, (Q i).rank
  E : Fin n → CMatrix m
  projection : ∀ i, IsStarProjection (E i)
  orthogonal : Pairwise (fun i j => E i * E j = 0)
  sum_one : ∑ i, E i = 1
  J : Fin n → Matrix (Fin d) (Fin m) ℂ
  initial : ∀ i, (J i)ᴴ * J i = E i
  final : ∀ i, J i * (J i)ᴴ = Q i
  v : Fin h → UnitaryMatrix m
  reducing : ∀ i j, Commute (E i) (v j).val
  T : Matrix (Fin m) (Fin d) ℂ
  stack : T = ∑ i, (J i)ᴴ
  gram : Tᴴ * T = ∑ i, Q i
  column_energy : matrixIntertwiningEnergy d U v T ≤ ∑ i, matrixCoordinateEnergy U (Q i)
  pieces_energy : ∑ i, matrixIntertwiningEnergy d v U (J i) ≤
    ∑ i, matrixCoordinateEnergy U (Q i)

end MIPStar.Connes.Stack
