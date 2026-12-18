module

public import Connes.CrownTuned

@[expose] public section
/-! Relative smoothing. These heat budgets apply to both tuples even
at the larger input tolerance 2⁻⁴⁷²⁰. -/
namespace MIPStar.Connes.Crown

open RootSOS ThomGame.Analysis
noncomputable section

theorem rapid_budget {lam ε : ℝ} (hl : 1/512 ≤ lam) (hp : 0 ≤ ε)
    (he : ε ≤ tiny 9376) :
    ((2^26 : ℕ) : ℝ) * Real.sqrt ε ≤ tiny 4660 ∧
    Real.sqrt (Real.exp (-((2^26 : ℕ) : ℝ)*lam) + ε/lam) ≤ tiny 4660 := by
  have hpos : 0 < lam := by linarith
  constructor
  · apply (sq_le_sq₀ (by positivity) (tiny_pos _).le).mp
    rw [mul_pow, Real.sq_sqrt hp, tiny_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by decide))
  · apply Real.sqrt_le_iff.mpr
    refine ⟨(tiny_pos _).le,?_⟩
    rw [tiny_pow]
    have a : Real.exp (-((2^26 : ℕ) : ℝ)*lam) ≤ tiny 9321 := by
      apply le_trans _ (exp_tiny 9321)
      rw [Real.exp_le_exp]
      push_cast
      linarith
    have b : ε/lam ≤ tiny 9321 := by
      calc
        _ ≤ ε/(1/512) := div_le_div_of_nonneg_left hp (by norm_num) hl
        _ = 2^9*ε := by ring
        _ ≤ 2^9*tiny 9376 := mul_le_mul_of_nonneg_left he (by positivity)
        _ ≤ _ := tiny_mul (by decide)
    exact (add_le_add a b).trans_eq (tiny_two 9320)

/-- Gluing the quadratic weak gaps to each of the two short powers. -/
theorem rapid_heat {d h : ℕ} [NeZero d] [NeZero h] {lam a : ℝ}
    (U : Fin h → UnitaryMatrix d) (hl : 1/512 ≤ lam) (hm : lam ≤ 1)
    (h0 : 0 ≤ a) (ha : a ≤ 2^32 * tiny 4720)
    (hg : FiniteMatrixWeakGap U lam (a^2)) : Good U (2^26) (tiny 4660) := by
  intro X hx
  rw [cost_egy,cost_egy]
  have e : a^2 ≤ tiny 9376 := by
    have k := ha.trans (tiny_mul (k := 4688) (by decide))
    exact (pow_le_pow_left₀ h0 k 2).trans_eq (tiny_pow _ _)
  obtain ⟨r,t⟩ := rapid_budget hl (sq_nonneg a) e
  have z : heatError (tiny 2310) = tiny 4660 := error_val _
  rw [← z] at r t
  rw [← z]
  exact heat_tuned U hl hm (sq_nonneg a) hg _ r t X hx

#print axioms rapid_heat

end
end MIPStar.Connes.Crown
