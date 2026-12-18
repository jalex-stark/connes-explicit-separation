module

public import Connes.CrownReady
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
/-! FINITE2 §2. The concrete smoothing tolerance 2⁻⁴⁵⁵⁰ and input 2⁻¹⁹⁰⁰⁰.
Only exponent arithmetic is required for the two decay inequalities. -/
namespace MIPStar.Connes.Crown

open RootSOS ThomGame.Analysis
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

theorem error_val (n : ℕ) : heatError (tiny n) = tiny ((n+20)*2) := by
  rw [heatError, ← tiny_pow, tiny_plus]
  rw [show tiny 20 = (2^20 : ℝ)⁻¹ by norm_num [tiny], div_eq_mul_inv]

theorem exp_tiny (n : ℕ) : Real.exp (-(n : ℝ)) ≤ tiny n := by
  have h : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (by linarith [Real.add_one_le_exp 1])
  rw [show -(n : ℝ) = n * (-1) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h n

/-- Decay for either gap, with ample slack for all integer Gram errors. -/
theorem tuned_budget {lam ε : ℝ} (hl : 1/512 ≤ lam) (hp : 0 ≤ ε)
    (he : ε ≤ tiny 18960) :
    ((2^26 : ℕ) : ℝ) * Real.sqrt ε ≤ heatError (tiny 4550) ∧
    Real.sqrt (Real.exp (-((2^26 : ℕ) : ℝ)*lam) + ε/lam) ≤ heatError (tiny 4550) := by
  have hpos : 0 < lam := by linarith
  rw [error_val]
  constructor
  · apply (sq_le_sq₀ (by positivity) (tiny_pos _).le).mp
    rw [mul_pow, Real.sq_sqrt hp, tiny_pow]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by decide))
  · apply Real.sqrt_le_iff.mpr
    refine ⟨(tiny_pos _).le,?_⟩
    rw [tiny_pow]
    have a : Real.exp (-((2^26 : ℕ) : ℝ)*lam) ≤ tiny 18281 := by
      apply le_trans _ (exp_tiny 18281)
      rw [Real.exp_le_exp]
      push_cast
      linarith
    have b : ε/lam ≤ tiny 18281 := by
      calc
        _ ≤ ε/(1/512) := div_le_div_of_nonneg_left hp (by norm_num) hl
        _ = 2^9*ε := by ring
        _ ≤ 2^9*tiny 18960 := mul_le_mul_of_nonneg_left he (by positivity)
        _ ≤ _ := tiny_mul (by decide)
    exact (add_le_add a b).trans_eq (tiny_two 18280)

#print axioms tuned_budget

end
end MIPStar.Connes.Crown
