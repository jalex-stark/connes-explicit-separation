module

public import Connes.TerminalWindow
public import Connes.Refine.Recover
public import Connes.GyzInterface

@[expose] public section
/-!
# Weighted spectral bands

The trace budget is charged by individual vertices. Only the retained
vertices need small radii. The basal radius controls scalar mixing
and the lower spectral band, uniformly on the retained rectangles.
-/
namespace MIPStar.Connes.Bands

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

def mass {m : ℕ} (X : CMatrix m) := (normalizedTrace X).re

structure Data (m : ℕ) (I : Type) [NeZero m] [Fintype I] [DecidableEq I] where
  F : CMatrix m →CP CMatrix m
  E : I → CMatrix m
  one : F 1 = 1
  trace : ∀ Z, normalizedTrace (F Z) = normalizedTrace Z
  pair : ∀ X Y, normalizedTrace (star (F X) * Y) = normalizedTrace (star X * F Y)
  projection : ∀ i, IsStarProjection (E i)
  nonzero : ∀ i, E i ≠ 0
  orthogonal : Pairwise (fun i j => E i * E j = 0)
  sum_one : ∑ i, E i = 1
  module_map : ∀ A X B, A ∈ matrixPartitionScalarAlgebra E → B ∈ matrixPartitionScalarAlgebra E →
    F (A * X * B) = A * F X * B
  base : ℝ
  budget : ℝ
  radii : I → ℝ
  S : Finset I
  base_pos : 0 < base
  mixing : matrixScalarMixingError E F.toLinearMap ≤ base^4
  lower : ∀ i, base ≤ radii i
  upper : ∀ i ∈ S, radii i ≤ 1/4096
  cost : (∑ i, radii i * mass (E i)) ≤ budget
  loss : mass (1 - ∑ i : S, E i.val) ≤ 4096*budget
  bands : ∀ i ∈ S, ∀ j ∈ S, ∀ (a : ℝ) (X : CMatrix m), X ≠ 0 →
      E i * X = X → X * E j = X → F X = (a : ℂ) • X →
      (-base ≤ a ∧ a ≤ base) ∨ (1-max (radii i) (radii j) ≤ a ∧ a ≤ 1)

end
end MIPStar.Connes.Bands
