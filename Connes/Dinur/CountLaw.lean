import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An all-win estimate from the common distribution of the number of losses.
The input inequalities are unnormalized. The one-coordinate exposure estimate
and the finite numerical certificate are separate hypotheses. -/
namespace MIPStar.Connes.Dinur.CountLaw
open Real Finset
noncomputable section
set_option maxHeartbeats 500000

/-- Probability of inspecting no bad slot if exactly f among N are bad. -/
def avoid (N j f : ℕ) : ℝ := ((N-f).choose j : ℝ) / (N.choose j : ℝ)

theorem avoid_nonneg (N j f : ℕ) : 0 ≤ avoid N j f := by unfold avoid; positivity

theorem avoid_zero {N j : ℕ} (hj : j ≤ N) : avoid N j 0 = 1 := by
  unfold avoid
  rw [Nat.sub_zero,div_self]
  exact_mod_cast (Nat.choose_pos hj).ne'

theorem avoid_large {N j f : ℕ} (h : N-f < j) : avoid N j f = 0 := by
  simp [avoid,Nat.choose_eq_zero_of_lt h]

theorem more_losses {N j f : ℕ} (hf : f < N) (h : j ≤ N-f) :
    avoid N j (f+1) * ((N:ℝ)-f) = avoid N j f * (N-(f:ℝ)-j) := by
  have H := Nat.choose_mul_succ_eq (N-(f+1)) j
  rw [show N-(f+1)+1 = N-f by omega] at H
  have H' : (↑((N-(f+1)).choose j) : ℝ) * ↑(N-f) =
      ↑((N-f).choose j) * ↑(N-f-j) := by exact_mod_cast H
  rw [Nat.cast_sub h,Nat.cast_sub hf.le] at H'
  unfold avoid
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,H']

private theorem choose_ratio (n j : ℕ) :
    (↑(n.choose (j+1)) : ℝ)*(j+1) = ↑(n.choose j)*(n-(j:ℝ)) := by
  by_cases h : j ≤ n
  · have H : (↑(n.choose (j+1)) : ℝ)*↑(j+1) = ↑(n.choose j)*↑(n-j) := by
      exact_mod_cast Nat.choose_succ_right_eq n j
    simpa only [Nat.cast_sub h,Nat.cast_add,Nat.cast_one] using H
  · simp [Nat.choose_eq_zero_of_lt (show n < j from by omega),
      Nat.choose_eq_zero_of_lt (show n < j+1 from by omega)]

theorem more_tests {N j f : ℕ} (hj : j < N) (hf : f ≤ N) :
    (avoid N j f - avoid N (j+1) f) * ((N:ℝ)-j) = f * avoid N j f := by
  have a : 0 < (N.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj.le
  have b : 0 < (N.choose (j+1) : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have e := choose_ratio (N-f) j
  rw [Nat.cast_sub hf] at e
  have d := choose_ratio N j
  have t : avoid N (j+1) f * ((N:ℝ)-j) = avoid N j f * (N-(f:ℝ)-j) := by
    unfold avoid
    field_simp
    linarith only [congrArg (fun x : ℝ => ↑((N-f).choose (j+1))*x) d,
      congrArg (fun x : ℝ => ↑(N.choose (j+1))*x) e]
  rw [sub_mul,t]
  ring

def pass (N : ℕ) (p : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ f ∈ range (N+1), p f * avoid N j f

theorem all_tests (N : ℕ) (p : ℕ → ℝ) : pass N p N = p 0 := by
  unfold pass
  rw [sum_eq_single_of_mem 0 (by simp),avoid_zero le_rfl,mul_one]
  intro f hf h
  have fit := mem_range.mp hf
  rw [avoid_large (by omega : N-f < N),mul_zero]

theorem moment {N j : ℕ} (hj : j < N) (p : ℕ → ℝ) :
    (pass N p j - pass N p (j+1)) * ((N:ℝ)-j) =
       ∑ f ∈ range (N+1), p f * avoid N j f * f := by
  unfold pass
  rw [← sum_sub_distrib,sum_mul]
  apply sum_congr rfl
  intro f hf
  have fit := mem_range.mp hf
  rw [← mul_sub,mul_assoc,more_tests hj (show f ≤ N by omega)]
  ring

theorem tangent (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (1-a)*x - exp (-a) ≤ x*log x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    linarith only [exp_pos (-a)]
  have t := log_le_sub_one_of_pos (div_pos (exp_pos (-a)) h)
  rw [log_div (exp_pos _).ne' h.ne',log_exp] at t
  have k := mul_le_mul_of_nonneg_right t h.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at k
  linarith only [k]

#print axioms more_losses
#print axioms more_tests
#print axioms all_tests
#print axioms moment
#print axioms tangent
end
end MIPStar.Connes.Dinur.CountLaw
