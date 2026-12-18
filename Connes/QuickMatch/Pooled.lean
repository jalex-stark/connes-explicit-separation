module

public import Connes.LiftCut.Regular

@[expose] public section
/-!
# Pooled test at shorter times

Adapt OneMatch.PriceBound and Pool. The corrected tuple costs 512
on the input energy root, so the same absorption works at n ≥ 2³².
-/
namespace MIPStar.Connes.QuickMatch

open Matrix ThomGame.Analysis Crown Terminal Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {W : Fin h → UnitaryMatrix m} {n : ℕ}
    {A B X Y V : CMatrix m} {δ b g : ℝ} {w : Window}

open OneMatch (energy_sum clip_left clip_right clip_op)
variable [NeZero m] [NeZero h] {D : CMatrix m} {s : ℝ}

def Control (w : Window) (W : Fin h → UnitaryMatrix m) : Prop :=
  ∀ X, matrixOpNorm X ≤ 1 → ∃ Y, matrixOpNorm Y ≤ 1 ∧
    hsNorm (X - Y) ≤ 512 * Real.sqrt (matrixCoordinateEnergy W X) + w.buffer ∧
    Real.sqrt (matrixCoordinateEnergy W Y) ≤ w.root

omit [NeZero h] in
theorem move_bound (hn : (2:ℝ)^32 ≤ n) (hd : hsNorm D^2 ≤ s)
    (he : (n:ℝ)*matrixCoordinateEnergy W X ≤ 4*s)
    (hy : hsNorm (X-Y) ≤ 512*Real.sqrt (matrixCoordinateEnergy W X) + b) :
    (metric m).dot D (X-Y) ≤ 3/64*s + 8*b^2 := by
  refine ((dot_cs _ _).trans (mul_le_mul_of_nonneg_left hy (hsNorm_nonneg _))).trans ?_
  have hh := (mul_le_mul_of_nonneg_right hn (matrixCoordinateEnergy_nonneg W X)).trans he
  have hl := sq_nonneg (hsNorm D - 2^15 * Real.sqrt (matrixCoordinateEnergy W X))
  rw [sub_sq,mul_pow,Real.sq_sqrt (matrixCoordinateEnergy_nonneg W X)] at hl
  linarith only [hd,hh,hl,sq_nonneg (hsNorm D-16*b),sq_nonneg (hsNorm D)]

variable {I : Type*} [Fintype I]

end
end MIPStar.Connes.QuickMatch
