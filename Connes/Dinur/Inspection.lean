import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic

/-! Scalar and finite checks for subspace inspection. The integer
tail recurrence is proved against the sum, then run in the kernel.
The Hilbert and rate implications consume the paper estimates. -/
namespace MIPStar.Connes.Dinur.Inspection
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def terms (K : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | d+1 => let p := terms K d
           (p.1+p.2, (p.2*(K-d)*3)/(d+1))

theorem terms_eq (K d : ℕ) :
    terms K d = (∑ i ∈ range d, K.choose i * 3^i, K.choose d * 3^d) := by
  induction d with
  | zero => simp [terms]
  | succ d ih =>
    rw [terms, ih, sum_range_succ]
    dsimp
    congr 1
    rw [show K.choose d * 3^d * (K-d) * 3 = K.choose (d+1) * 3^(d+1) * (d+1) by
      rw [pow_succ, mul_right_comm (K.choose (d+1)), Nat.choose_succ_right_eq]
      ring]
    exact Nat.mul_div_cancel _ (Nat.succ_pos _)

def mask (m K d : ℕ) : Prop :=
  (2^m-1) * (∑ i ∈ range d, K.choose i * 3^i) < 4^K

theorem code_check (m K d : ℕ) (h : (2^m-1)*(terms K d).1 < 4^K) : mask m K d := by
  rw [terms_eq] at h
  exact h

theorem final_binary : mask 59 96 32 := by
  apply code_check
  decide +kernel

theorem next_binary : mask 132 160 40 := by
  apply code_check
  decide +kernel

theorem final_mixed : mask 56 96 33 := by
  apply code_check
  decide +kernel

theorem next_mixed : mask 176 232 62 := by
  apply code_check
  decide +kernel

section
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

end

theorem end_binary {s a x : ℝ}
    (hx : x^2 ≤ 1-s) (ha : a^2 ≤ 0.000317)
    (h : 0 ≤ a+0.964607*x)
    (bound : s ≤ (a+0.964607*x)^2) :
    s < 0.495 := by
  by_contra! bad
  have h₁ : a ≤ 0.017805 := by nlinarith only [ha]
  have h₂ : x ≤ 0.710634 := by nlinarith only [bad,hx]
  have h₃ : a+0.964607*x ≤ 0.7034 := by linarith only [h₁,h₂]
  nlinarith only [h,h₃,bound,bad]

end MIPStar.Connes.Dinur.Inspection
