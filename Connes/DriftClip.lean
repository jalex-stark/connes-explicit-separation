module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Scalar estimates for the reverse direction of NORMALIZATION.md, §6.
The centring constant is chosen for zero mean. No bound on the heights is needed. -/
namespace MIPStar.ConnesDrift

open Finset Real
noncomputable section

/-- Logarithmic height loss from the block adjoint formula, equation (4). -/
def drop (x y : ℝ) : ℝ := max 0 (1 - Real.exp (y - x))

/-- Clipping at unit distance from the chosen centre. -/
def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem lo (x : ℝ) : -1 ≤ clip x := le_max_left _ _

theorem hi (x : ℝ) : clip x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem clip_small {x : ℝ} (h : -1 ≤ x) (k : x ≤ 1) : clip x = x := by
  rw [clip, min_eq_right k, max_eq_right h]

theorem clip_large {x : ℝ} (h : 1 ≤ x) : clip x = 1 := by
  rw [clip, min_eq_left h, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]

theorem clip_low {x : ℝ} (h : x ≤ -1) : clip x = -1 := by
  rw [clip, max_eq_left ((min_le_right _ _).trans h)]

theorem drop_nonneg (x y : ℝ) : 0 ≤ drop x y := le_max_left _ _

theorem drop_one (x y : ℝ) : drop x y ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (Real.exp_pos _).le)

private theorem clip_step {x y : ℝ} (h : y ≤ x) : clip x - clip y ≤ x - y := by
  unfold clip
  rcases le_total x 1 with hx|hx
  · rw [min_eq_right hx, min_eq_right (h.trans hx)]
    rcases le_total (-1) x with hx'|hx'
    · rw [max_eq_right hx']
      linarith [le_max_right (-1 : ℝ) y]
    · rw [max_eq_left hx', max_eq_left (h.trans hx')]
      linarith
  · rw [min_eq_left hx, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    rcases le_total y 1 with hy|hy
    · rw [min_eq_right hy]
      linarith [le_max_right (-1 : ℝ) y]
    · rw [min_eq_left hy, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      linarith

/-- Forward flow controls the positive increment, independently of the centre. -/
theorem downhill (x y c : ℝ) :
    max 0 (clip (x - c) - clip (y - c)) ≤ 3 * drop x y := by
  have hd := drop_nonneg x y
  refine max_le (by linarith) ?_
  rcases le_total x y with h|h
  · have h' : clip (x-c) ≤ clip (y-c) :=
      max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_right h _))
    linarith
  let a := clip (x-c) - clip (y-c)
  have h1 : a ≤ x - y := by
    dsimp [a]
    linarith [clip_step (sub_le_sub_right h c)]
  have h2 : a ≤ 2 := by
    dsimp [a]
    linarith [hi (x-c), lo (y-c)]
  have h3 : 1 + a ≤ Real.exp (x-y) := by linarith [Real.add_one_le_exp (x-y)]
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (y-x)).le
  rw [← Real.exp_add, show x-y+(y-x) = 0 by ring, Real.exp_zero] at h4
  have h5 : 0 ≤ 1 - Real.exp (y-x) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr h))
  calc
    a ≤ (1+a) * (1 - Real.exp (y-x)) := by linarith
    _ ≤ 3 * (1 - Real.exp (y-x)) :=
      mul_le_mul_of_nonneg_right (by linarith) h5
    _ ≤ 3 * drop x y := by exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

/-- A saturated endpoint pays for the entire reverse cost by its square. -/
theorem uphill (x y c : ℝ) :
    drop x y ≤ max 0 (clip (x-c) - clip (y-c)) + clip (x-c)^2 + clip (y-c)^2 := by
  have h0 := le_max_left (0 : ℝ) (clip (x-c) - clip (y-c))
  have h := drop_one x y
  by_cases hx : 1 ≤ clip (x-c)^2
  · linarith [sq_nonneg (clip (y-c))]
  by_cases hy : 1 ≤ clip (y-c)^2
  · linarith [sq_nonneg (clip (x-c))]
  have inner (z : ℝ) (hz : ¬1 ≤ clip z ^ 2) : clip z = z := by
    apply clip_small
    · by_contra! e
      rw [clip_low e.le] at hz
      norm_num at hz
    · by_contra! e
      rw [clip_large e.le] at hz
      norm_num at hz
  have e1 := inner _ hx
  have e2 := inner _ hy
  have h1 := le_max_right (0 : ℝ) (clip (x-c) - clip (y-c))
  unfold drop
  exact max_le (by linarith [sq_nonneg (clip (x-c)), sq_nonneg (clip (y-c))])
    (by linarith [sq_nonneg (clip (x-c)), sq_nonneg (clip (y-c)), Real.add_one_le_exp (y-x)])

variable {I : Type*} [Fintype I]

/-- Each conditional height law admits a clipped statistic with exactly zero mean,
including the case of zero total weight. -/
theorem centre (m x : I → ℝ) (hm : ∀ i, 0 ≤ m i) :
    ∃ c : ℝ, ∑ i, m i * clip (x i - c) = 0 := by
  let b := 1 + ∑ i, |x i|
  have hb : 0 ≤ b := by unfold b; positivity
  have hl (i : I) : |x i| ≤ ∑ j, |x j| :=
    single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (mem_univ i)
  let f : ℝ → ℝ := fun c => ∑ i, m i * clip (x i - c)
  have hf : Continuous f := by unfold f clip; fun_prop
  have hneg : 0 ≤ f (-b) := by
    apply sum_nonneg
    intro i _
    have hx : 1 ≤ x i - -b := by unfold b; linarith [hl i, neg_le_abs (x i)]
    rw [clip_large hx, mul_one]
    exact hm i
  have hpos : f b ≤ 0 := by
    apply sum_nonpos
    intro i _
    have hx : x i - b ≤ -1 := by unfold b; linarith [hl i, le_abs_self (x i)]
    rw [clip_low hx, mul_neg_one]
    exact neg_nonpos.mpr (hm i)
  obtain ⟨c, _, hc⟩ := intermediate_value_Icc' (neg_le_self hb) hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f b) (f (-b)) from ⟨hpos, hneg⟩)
  exact ⟨c,hc⟩

#print axioms downhill
#print axioms uphill
#print axioms centre

end
end MIPStar.ConnesDrift
