module

public import Connes.Snap.Distance
public import Connes.Snap.Timeline
public import Connes.CapPrice.Weighted

@[expose] public section
/-!
# A model on the smoothed tests

The lifted distance is asserted only for actual inputs of energy root
at most w.root. The compressed algebra has uniformly small energy.
-/
namespace MIPStar.Connes.Snap

open ThomGame.Analysis Crown Terminal Matrix
open Padding (size size_pos L basic)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {m h : ℕ} {W : Fin h → UnitaryMatrix m}
variable {w : Window} {r : Plan} {g u : ℝ}

structure Model (w : Window) (W : Fin h → UnitaryMatrix m) where
  N : ℕ
  pos : NeZero N
  L : Matrix (Fin N) (Fin m) ℂ
  iso : Lᴴ * L = 1
  D : StarSubalgebra ℂ (CMatrix N)
  distance : ∀ X, matrixOpNorm X ≤ 1 → Real.sqrt (matrixCoordinateEnergy W X) ≤ w.root →
    ∃ Z ∈ D, matrixOpNorm Z ≤ 1 ∧ rectHSNorm m (L * X * Lᴴ - Z) ≤ w.mixed
  energy : ∀ X ∈ D, matrixOpNorm X ≤ 1 →
    matrixCoordinateEnergy W (Lᴴ * X * L) ≤ 48 * CapPrice.budget w

end
end MIPStar.Connes.Snap
