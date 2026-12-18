module

public import Connes.CrownTuned

@[expose] public section
/-! Bounds relative to the Hilbert–Schmidt norm of the initial projection.
Use exponent arithmetic throughout, including for very small projections. -/

namespace MIPStar.Connes.Weighted

open Crown

noncomputable section

def budget (n : ℕ) (a : ℝ) : ℝ := tiny n * a

variable {n m k : ℕ} {a b : ℝ}

theorem budget_zero (a : ℝ) : budget 0 a = a := by simp [budget, tiny]

theorem budget_nonneg (n : ℕ) (ha : 0 ≤ a) : 0 ≤ budget n a :=
  mul_nonneg (tiny_pos _).le ha

theorem budget_pos (n : ℕ) (ha : 0 < a) : 0 < budget n a :=
  mul_pos (tiny_pos _) ha

theorem budget_le (ha : 0 ≤ a) (h : n ≤ m) : budget m a ≤ budget n a :=
  mul_le_mul_of_nonneg_right (tiny_anti h) ha

theorem budget_self (n : ℕ) (ha : 0 ≤ a) : budget n a ≤ a := by
  simpa only [budget_zero] using budget_le ha (Nat.zero_le n)

theorem budget_double (n : ℕ) (a : ℝ) :
    budget (n+1) a + budget (n+1) a = budget n a := by
  rw [budget, budget, ← add_mul, tiny_two]

theorem budget_sum (ha : 0 ≤ a) (h : k < n) (h' : k < m) :
    budget n a + budget m a ≤ budget k a :=
  (add_le_add (budget_le ha (Nat.succ_le_of_lt h))
    (budget_le ha (Nat.succ_le_of_lt h'))).trans_eq (budget_double _ _)

theorem budget_shift (ha : 0 ≤ a) (h : k+m ≤ n) :
    2^m * budget n a ≤ budget k a := by
  rw [budget, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (tiny_mul h) ha

theorem budget_scale (ha : 0 ≤ a) {r : ℝ} (hr : r ≤ 2^m) (h : k+m ≤ n) :
    r * budget n a ≤ budget k a :=
  (mul_le_mul_of_nonneg_right hr (budget_nonneg _ ha)).trans (budget_shift ha h)

theorem budget_mul (n m : ℕ) (a b : ℝ) :
    budget n a * budget m b = budget (n+m) (a*b) := by
  rw [budget, budget, budget, tiny_plus]
  ring

theorem budget_sq (n : ℕ) (a : ℝ) : (budget n a)^2 = budget (n*2) (a^2) := by
  rw [budget, mul_pow, tiny_pow, budget]

theorem budget_apply (n m : ℕ) (a : ℝ) :
    budget n (budget m a) = budget (n+m) a := by
  rw [budget, budget, budget, tiny_plus, mul_assoc]

theorem budget_mono (n : ℕ) (h : a ≤ b) : budget n a ≤ budget n b :=
  mul_le_mul_of_nonneg_left h (tiny_pos _).le

theorem budget_tiny (n : ℕ) : budget n 1 = tiny n := mul_one _

end
end MIPStar.Connes.Weighted
