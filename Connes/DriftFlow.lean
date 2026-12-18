module

public import Connes.DriftClip

@[expose] public section
/-! The finite stationary-flow argument of NORMALIZATION.md, §6.
Indices may include both central block labels and the independent signs. -/
namespace MIPStar.ConnesDrift

open Finset Real
noncomputable section

/-- The forward and backward retained masses use the same rectangular norm.
This is the scalar implication (3) to (4), with the orientation made explicit. -/
theorem retained {x y p f r : ℝ} (hp : 0 ≤ p) (h : 0 ≤ f) (hf : f ≤ p) (hr : r ≤ p)
    (eq : r = Real.exp (x-y) * f) :
    p * drop x y ≤ p - f ∧ p - r ≤ p - f + p * drop y x := by
  constructor
  · have ht := mul_le_mul_of_nonneg_left hr (Real.exp_pos (y-x)).le
    rw [eq, ← mul_assoc, ← Real.exp_add, show y-x+(x-y)=0 by ring, Real.exp_zero,
      one_mul] at ht
    rw [drop, mul_max_of_nonneg _ _ hp, mul_zero]
    exact max_le (sub_nonneg.mpr hf) (by linarith)
  · have hd := drop_nonneg y x
    have h1 := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ)
      (1 - Real.exp (x-y))) h
    have h2 := mul_le_mul_of_nonneg_right hf hd
    unfold drop at h2 ⊢
    linarith

/-- The square of a clipped increment is bounded by one forward loss plus a
coboundary. The latter cancels under a stationary flow. -/
theorem local_square (x y c : ℝ) :
    (clip (x-c) - clip (y-c))^2 + 2*(clip (x-c) - clip (y-c)) ≤ 12 * drop x y := by
  have ht := downhill x y c
  rcases le_total (clip (x-c)) (clip (y-c)) with h|h
  · have h1 : -2 ≤ clip (x-c) - clip (y-c) := by linarith [lo (x-c), hi (y-c)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (show 0 ≤ clip (x-c) - clip (y-c) + 2 by linarith), drop_nonneg x y]
  · have h1 : clip (x-c) - clip (y-c) ≤ 2 := by linarith [hi (x-c), lo (y-c)]
    rw [max_eq_right (sub_nonneg.mpr h)] at ht
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h)]

/-- The reverse increment uses a quadratic price for the saturated endpoints. -/
theorem local_reverse (x y c : ℝ) :
    drop y x + (clip (x-c) - clip (y-c)) ≤
      3 * drop x y + clip (x-c)^2 + clip (y-c)^2 := by
  have ht := downhill x y c
  have hr := uphill y x c
  rcases le_total (clip (x-c)) (clip (y-c)) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h)] at ht
    rw [max_eq_right (sub_nonneg.mpr h)] at hr
    linarith
  · rw [max_eq_right (sub_nonneg.mpr h)] at ht
    rw [max_eq_left (sub_nonpos.mpr h)] at hr
    linarith

variable {E : Type*} [Fintype E]

/-- Weighted zero mean bounds the second moment by the squared error of
any competing scalar, so the matrix proof need not choose a median. -/
theorem centred (m v : E → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hv : ∑ i, m i * v i = 0) (a : ℝ) :
    ∑ i, m i * v i ^ 2 ≤ ∑ i, m i * (v i - a)^2 := by
  have h (i : E) :
      m i * v i^2 - (2*a) * (m i*v i) ≤ m i * (v i-a)^2 := by
    linarith [mul_nonneg (hm i) (sq_nonneg a)]
  have ht := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_sub_distrib, ← mul_sum, hv, mul_zero, sub_zero] at ht
  exact ht

/-- A single flow. For conditional blocks use an edge index containing the
block, so the same centre appears at both endpoints. -/
structure Flow (E : Type*) [Fintype E] where
  w : E → ℝ
  x : E → ℝ
  y : E → ℝ
  c : E → ℝ
  pos : ∀ i, 0 ≤ w i
  balance : ∑ i, w i * (clip (x i - c i) - clip (y i - c i)) = 0

namespace Flow

variable (f : Flow E)

/-- Cost of descending in block size ratio. -/
def down : ℝ := ∑ i, f.w i * drop (f.x i) (f.y i)

/-- Cost in the reverse direction. -/
def up : ℝ := ∑ i, f.w i * drop (f.y i) (f.x i)

/-- Equation (7), with constant 12 rather than 16. -/
theorem gradient :
    ∑ i, f.w i * (clip (f.x i - f.c i) - clip (f.y i - f.c i))^2 ≤ 12 * f.down := by
  have h := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left
    (local_square (f.x i) (f.y i) (f.c i)) (f.pos i))
  simp only [mul_add, mul_left_comm (f.w _) (2 : ℝ), mul_left_comm (f.w _) (12 : ℝ),
    sum_add_distrib, ← mul_sum, f.balance, mul_zero, add_zero] at h
  exact h

/-- No square root occurs in the bound on lost squared mass. -/
theorem reverse :
    f.up ≤ 3 * f.down + (∑ i, f.w i * clip (f.x i - f.c i)^2) +
      ∑ i, f.w i * clip (f.y i - f.c i)^2 := by
  have h := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left
    (local_reverse (f.x i) (f.y i) (f.c i)) (f.pos i))
  simp only [mul_add, mul_left_comm (f.w _) (3 : ℝ),
    sum_add_distrib, ← mul_sum, f.balance, add_zero] at h
  exact h

end Flow

#print axioms retained
#print axioms centred
#print axioms Flow.gradient
#print axioms Flow.reverse

end
end MIPStar.ConnesDrift
