import Deprecated.Connes.Phase3Obstruction.Start

/-! Upper bounds on the energy in units of an arbitrary nonnegative
real number, checked with integer arithmetic. Each entry is the
post-cycle bound and the last must be exactly the announced endpoint. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

variable {d n : ℕ} [NeZero d] {B : Base d} {X : CMatrix d}
variable {q e z : ℕ} {a : ℝ}

def valid (q e z : ℕ) : List ℕ → Bool
  | [] => e == z
  | x::xs => decide (5780000*e*q + 2^29*q^2 ≤ x^2) && valid q x z xs

theorem scaled {w : ℕ} (h : 5780000*e*q + 2^29*q^2 ≤ w^2) (ha : 0 ≤ a) :
    5780000*(e*a)*(q*a) + 2^29*(q*a)^2 ≤ (w*a)^2 := by
  have m : (5780000:ℝ)*e*q + 2^29*(q:ℝ)^2 ≤ (w:ℝ)^2 := by exact_mod_cast h
  convert mul_le_mul_of_nonneg_right m (sq_nonneg a) using 1 <;> ring

theorem chain (xs : List ℕ) (h : valid q e z xs = true)
    (hc : Run B n xs.length (q*a) X) (ha : 0 ≤ a)
    (he : Real.sqrt (cost B.G X) ≤ e*a) :
    Real.sqrt (cost B.G ((Weighted.block B n ^ xs.length) X)) ≤ z*a := by
  induction xs generalizing X e with
  | nil =>
    simp only [valid, beq_iff_eq] at h
    simpa only [List.length_nil,pow_zero,Module.End.one_apply,h] using he
  | cons w xs ih =>
    rw [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    have step := (hc 0 (Nat.succ_pos _)).gain
    rw [pow_zero,Module.End.one_apply] at step
    rw [List.length_cons,pow_succ,Module.End.mul_apply]
    apply ih h.2 _ _
    · intro i hi
      have hh := hc (i+1) (Nat.succ_lt_succ hi)
      rwa [pow_succ,Module.End.mul_apply] at hh
    · apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, step.trans ((add_le_add_left ?_ _).trans (scaled h.1 ha))⟩
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)

/-- Accumulated motion bound with the terminal (nonnegative) energy discarded. -/
def travel (k e q : ℕ) := 282*e + k*((20480+282*2^24)*q)

theorem journey {k : ℕ} (hc : Run B n k (q*a) X)
    (he : Real.sqrt (cost B.G X) ≤ e*a) :
    hsNorm (X - (Weighted.block B n ^ k) X) ≤ travel k e q * a := by
  apply le_trans (le_add_of_nonneg_right (by positivity) |>.trans hc.travel)
  unfold travel
  push_cast
  linarith only [he]

#print axioms chain
#print axioms journey
end MIPStar.Connes.Phase3Obstruction
