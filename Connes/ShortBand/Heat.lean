module

public import Connes.ShortBand.Interface

@[expose] public section
/-! The rectangular conditions for the two finite Markov powers. -/
namespace MIPStar.Connes.ShortBand
open ThomGame.Analysis ShortPole ShortLine Finset
open Bands (mass mass_pos mass_mono exchange gram subtract)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

open Terminal (Window)
open QuickMatch (Control)
open Crown

variable {h n : ℕ} {W : Fin h → UnitaryMatrix m} {w : Window} {g : ℝ}

omit [NeZero m] in
theorem powers (A : CMatrix m →ₗ[ℂ] CMatrix m) (X : CMatrix m) (b : ℝ)
    (he : A X = (b:ℂ) • X) (k : ℕ) : (A^k) X = ((b^k:ℝ):ℂ) • X := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Module.End.mul_apply,he,map_smul,ih,smul_smul,pow_succ',Complex.ofReal_mul]

theorem active (W : Fin h → UnitaryMatrix m) (w : Window) (X : CMatrix m) :
    0 ≤ (normalizedTrace (star X * heat W w.steps X)).re := by
  have h := Refine.positive W w.steps_even 1 X
  rw [mul_one,metric_complex] at h
  exact h

omit [NeZero m] in
theorem iterate (W : Fin h → UnitaryMatrix m) (w : Window) (X : CMatrix m) (b : ℝ)
    (he : heat W w.steps X = (b:ℂ) • X) : heat W w.total X = ((b^128:ℝ):ℂ) • X := by
  have aux (k : ℕ) : heat W (w.steps*k) X = ((b^k:ℝ):ℂ) • X := by
    rw [heat,pow_mul]
    exact powers (heat W w.steps) X b he k
  rw [Window.total,show (2:ℕ)^7 = 128 by norm_num]
  exact aux 128

variable [NeZero h]

end
end MIPStar.Connes.ShortBand
