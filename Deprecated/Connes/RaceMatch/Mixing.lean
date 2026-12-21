import Connes.RaceMatch.Mixing
import Deprecated.Connes.LiftCut.Locate

/-! Declarations formerly in `Connes.RaceMatch.Mixing` that no main theorem uses. -/

/-!
# Two different diagonal mixing tolerances

The short power only needs 1/64 mixing in order to test a rectangular
eigenmatrix by its singular-value clamp. The long power automatically
has much smaller error. Use sixteen subintervals to achieve the required decay at ng ≥ 5.
-/
namespace MIPStar.Connes.RaceMatch

open Matrix AltPort Crown Terminal Finset
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {W : Fin h → UnitaryMatrix m} {n : ℕ}
    {A B X Y V : CMatrix m} {δ b g : ℝ} {w : Window}

theorem final_power (hw : Works w g) : (1-g)^w.total ≤ w.rho^4 := by
  rw [Window.total,pow_mul]
  refine (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hw.upper) w.steps) (initial hw) _).trans ?_
  have ht : (1/2:ℝ)^128 ≤ w.rho :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hw.wide
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 4)

variable [NeZero m] [NeZero h]

theorem long (hw : Works w g) (P : MatrixScalarGapPartition W g) (hne : ∀ i, P.E i ≠ 0) :
    matrixScalarMixingError P.E (heat W w.total) ≤ w.rho^4 :=
  (P.scalarCornerError_le hw.upper hne w.total).trans (final_power hw)

end
end MIPStar.Connes.RaceMatch
