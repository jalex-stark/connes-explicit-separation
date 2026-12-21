import Connes.LiftCut.Regular

/-!
# Pooled test at shorter times

Adapt OneMatch.PriceBound and Pool. The corrected tuple costs 512
on the input energy root, so the same absorption works at n ≥ 2³².
-/
namespace MIPStar.Connes.QuickMatch

open Matrix AltPort Crown Terminal Finset
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {W : Fin h → UnitaryMatrix m} {n : ℕ}
    {A B X Y V : CMatrix m} {δ b g : ℝ} {w : Window}

open OneMatch (energy_sum clip_left clip_right clip_op)
variable [NeZero m] [NeZero h] {D : CMatrix m} {s : ℝ}

def Control (w : Window) (W : Fin h → UnitaryMatrix m) : Prop :=
  ∀ X, matrixOpNorm X ≤ 1 → ∃ Y, matrixOpNorm Y ≤ 1 ∧
    hsNorm (X - Y) ≤ 512 * Real.sqrt (matrixCoordinateEnergy W X) + w.buffer ∧
    Real.sqrt (matrixCoordinateEnergy W Y) ≤ w.root

variable {I : Type*} [Fintype I]

end
end MIPStar.Connes.QuickMatch
