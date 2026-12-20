import Connes.Dinur.ShiftCost
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exponential upper tails for finite product laws. We allow rounding the
mean upwards. The second moment is computed about that same center. -/
namespace MIPStar.Connes.Dinur.Packing
open Finset Real
noncomputable section
set_option maxHeartbeats 1800000

def poly (b : ℝ) := 1/2 + b/6 + b^2/18

/-- A degree-four exponential majorant for the radii used in the caps. -/
theorem majorant {x b : ℝ} (h : |x| ≤ b) (hb : b ≤ 1) :
    exp x ≤ 1+x+x^2*poly b := by
  have hx := h.trans hb
  have t := (le_abs_self _).trans (Real.exp_bound hx (show 0 < (5:ℕ) by decide))
  norm_num [Nat.factorial, sum_range_succ] at t
  have a : |x|^5 ≤ x^4 := by
    calc
      _ = |x|^2 * |x|^2 * |x| := by ring
      _ = x^4 * |x| := by rw [sq_abs]; ring
      _ ≤ x^4 := mul_le_of_le_one_right (by positivity) hx
  have c := mul_le_mul_of_nonneg_left ((le_abs_self x).trans h) (sq_nonneg x)
  have e := mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr (h.trans (le_abs_self b))) (sq_nonneg x)
  unfold poly
  linarith only [t,a,c,e,show 0 ≤ x^4 by positivity]

variable {ι : Type*} [Fintype ι] {w p : ι → ℝ} {μ v R s : ℝ}

/-- One marginal of one trial. -/
structure Law (p w : ι → ℝ) (μ v R : ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  mass : ∑ i, p i = 1
  mean : ∑ i, p i * (w i - μ) ≤ 0
  moment : ∑ i, p i * (w i - μ)^2 ≤ v
  radius : ∀ i, |w i - μ| ≤ R

theorem Law.mgf (h : Law p w μ v R) (hs : 0 ≤ s) (hb : s*R ≤ 1)
    (hR : 0 ≤ R) :
    ∑ i, p i * exp (s*(w i - μ)) ≤ exp (s^2*poly (s*R)*v) := by
  have a : 0 ≤ s^2*poly (s*R) := by unfold poly; positivity
  calc
    _ ≤ ∑ i, (p i + s*(p i*(w i-μ)) + s^2*poly (s*R)*(p i*(w i-μ)^2)) := by
      apply sum_le_sum
      intro i _
      have b : |s*(w i-μ)| ≤ s*R := by
        rw [abs_mul, abs_of_nonneg hs]
        exact mul_le_mul_of_nonneg_left (h.radius i) hs
      apply (mul_le_mul_of_nonneg_left (majorant b hb) (h.pos i)).trans
      exact le_of_eq (by ring)
    _ ≤ 1+s^2*poly (s*R)*v := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h.mass]
      linarith only [mul_le_mul_of_nonneg_left h.mean hs, mul_le_mul_of_nonneg_left h.moment a]
    _ ≤ _ := by rw [add_comm]; exact add_one_le_exp _

def overflow (N : ℕ) (p w : ι → ℝ) (cap : ℝ) : ℝ :=
  ∑ a : Fin N → ι, if cap < ∑ i, w (a i) then ∏ i, p (a i) else 0

theorem Law.tail (h : Law p w μ v R) {N : ℕ} {cap r : ℝ}
    (hs : 0 ≤ s) (hb : s*R ≤ 1) (hR : 0 ≤ R)
    (price : N*(s^2*poly (s*R)*v) + r ≤ s*(cap-N*μ)) :
    overflow N p w cap ≤ exp (-r) := by
  let l := s*(cap-N*μ)
  have id (a : Fin N → ι) :
      (∏ i, p (a i)*exp (s*(w (a i)-μ))) =
        (∏ i, p (a i))*exp (s*((∑ i, w (a i))-N*μ)) := by
    rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, sum_sub_distrib]
    simp
  have em : 0 ≤ ∑ i, p i * exp (s*(w i-μ)) :=
    sum_nonneg fun i _ => mul_nonneg (h.pos i) (exp_pos _).le
  apply le_of_mul_le_mul_left _ (exp_pos l)
  calc
    exp l * overflow N p w cap ≤ (∑ i, p i * exp (s*(w i-μ)))^N := by
      rw [Fintype.sum_pow, overflow, mul_sum]
      apply sum_le_sum
      intro a _
      rw [id a]
      have pn : 0 ≤ ∏ i, p (a i) := prod_nonneg fun i _ => h.pos _
      split_ifs with ha
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub ha.le le_rfl) hs)) pn
      · rw [mul_zero]
        exact mul_nonneg pn (exp_pos _).le
    _ ≤ exp (s^2*poly (s*R)*v)^N :=
        pow_le_pow_left₀ em (h.mgf hs hb hR) _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      dsimp [l]
      linarith only [price]

#print axioms majorant
#print axioms Law.mgf
#print axioms Law.tail
end
end MIPStar.Connes.Dinur.Packing
