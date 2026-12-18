module

public import Connes.BroadClip.Press

@[expose] public section
/-! A finite chain of broad cuts followed by one compression. -/
namespace MIPStar.Connes.BroadClip
open ThomGame.Analysis Refine
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

inductive Path (β K A : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  | last {r e C L y C' v} (z : Last β K A r e C L y C' v) : Path β K A r e C L y C'
  | more {r e C L r' e' D L' y C'} (z : Step β K A r e C L r' e' D L')
      (p : Path β K A r' e' D L' y C') : Path β K A r e C L y C'

variable {d h n : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}
    {β A K r e C L a b k y C' : ℝ} {c : Channel U β} {Z : Fin n → CMatrix d}

theorem follow (g : Guard c (wall Z b k) K A) (w : Window U Z a b k A)
    (u : Batch U (wall Z b k) r e C L) (p : Path β K A r e C L y C') :
    ∃ Q : Fin n → CMatrix d, (∀ i, IsStarProjection (Q i)) ∧
      (∑ i, matrixCoordinateEnergy U (Q i)) ≤ y ∧ deficit Q ≤ C' ∧
      ∀ i, a • Q i ≤ Z i := by
  induction p with
  | last z => exact press g w u z
  | more z _ ih => exact ih (Classical.choice (broad g u z))

end
end MIPStar.Connes.BroadClip
