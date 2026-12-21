import Connes.CrownReady
import Mathlib.Analysis.Complex.ExponentialBounds

/-! FINITE2 §2. The concrete smoothing tolerance 2⁻⁴⁵⁵⁰ and input 2⁻¹⁹⁰⁰⁰.
Only exponent arithmetic is required for the two decay inequalities. -/
namespace MIPStar.Connes.Crown

open RootSOS AltPort
noncomputable section

/-- Dyadics as powers, including those far too small to print in decimal. -/
def tiny (n : ℕ) := (1/2 : ℝ)^n

theorem tiny_pos (n : ℕ) : 0 < tiny n := by unfold tiny; positivity

theorem tiny_anti {n m : ℕ} (h : m ≤ n) : tiny n ≤ tiny m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem tiny_plus (n m : ℕ) : tiny (n+m) = tiny n * tiny m := pow_add _ _ _

theorem tiny_pow (n k : ℕ) : (tiny n)^k = tiny (n*k) := (pow_mul _ _ _).symm

theorem tiny_shift (n m : ℕ) : 2^m * tiny (n+m) = tiny n := by
  rw [tiny_plus, mul_left_comm, show tiny m = (1/2:ℝ)^m from rfl, ← mul_pow]
  norm_num

theorem tiny_mul {n m k : ℕ} (h : k+m ≤ n) : 2^m * tiny n ≤ tiny k := by
  calc
    _ ≤ 2^m * tiny (k+m) := mul_le_mul_of_nonneg_left (tiny_anti h) (by positivity)
    _ = _ := tiny_shift k m

theorem tiny_two (n : ℕ) : tiny (n+1) + tiny (n+1) = tiny n := by
  rw [← two_mul]
  simpa only [pow_one] using tiny_shift n 1

end
end MIPStar.Connes.Crown
