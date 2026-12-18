module

public import Connes.GyzInterface

/-!
# Quadratic energy and level sets

Additional API for the signed test in FaceTest and the median estimate in Remedy.
Names and statements follow Gao, Yu and Zhi (FiniteWeightedEnergy, FiniteCheegerCuts,
SpectralStepCoarea). The variation bound applies the finite Cauchy–Schwarz inequality
once on the product type. It does not assume that the edge weights are symmetric.
-/

@[expose] public section
namespace MIPStar.Connes.MatrixSupport

open AltPort Finset MeasureTheory
open scoped BigOperators

variable {ι : Type*}

noncomputable def finiteCutVector [DecidableEq ι] (S : Finset ι) (i : ι) : ℝ :=
  if i ∈ S then 1 else 0

theorem real_pos_neg_sq (x : ℝ) : (max x 0) ^ 2 + (max (-x) 0) ^ 2 = x ^ 2 := by
  rcases le_total x 0 with hx | hx
  · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
  · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]

private theorem parts (x y : ℝ) :
    (max x 0 - max y 0)^2 + (max (-x) 0 - max (-y) 0)^2 ≤ (x-y)^2 := by
  have aux (s t : ℝ) : s * t ≤ max s 0 * max t 0 + max (-s) 0 * max (-t) 0 := by
    have rep (z : ℝ) : max z 0 - max (-z) 0 = z := by
      rcases le_total z 0 with h | h
      · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    conv_lhs => rw [← rep s, ← rep t]
    rw [sub_mul, mul_sub, mul_sub]
    linarith only [mul_nonneg (le_max_right s 0) (le_max_right (-t) 0),
      mul_nonneg (le_max_right (-s) 0) (le_max_right t 0)]
  nlinarith only [real_pos_neg_sq x, real_pos_neg_sq y, aux x y]

variable [Fintype ι]

/-- Total squared difference over directed edges. -/
noncomputable def finiteWeightedEnergy (w : ι → ι → ℝ) (a : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * (a j - a i)^2

/-- Total variation of the squared vertex weights. -/
noncomputable def finiteSquareVariation (w : ι → ι → ℝ) (a : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * |a j ^ 2 - a i ^ 2|

theorem finiteWeightedEnergy_nonneg (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j) (a : ι → ℝ) :
    0 ≤ finiteWeightedEnergy w a :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hw i j) (sq_nonneg _)

theorem finiteWeightedEnergy_pos_neg_le (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (a : ι → ℝ) (m : ℝ) :
    finiteWeightedEnergy w (fun i => max (a i - m) 0) +
      finiteWeightedEnergy w (fun i => max (-(a i - m)) 0) ≤ finiteWeightedEnergy w a := by
  unfold finiteWeightedEnergy
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by simpa using parts (a j - m) (a i - m)) (hw i j)

/-- Bound the second Cauchy–Schwarz factor using the two marginals. -/
private theorem marginal (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    {ρ : ℝ} (hrow : ∀ i, ∑ j, w i j = ρ / 4) (hcol : ∀ j, ∑ i, w i j = ρ / 4)
    (a : ι → ℝ) : (∑ i, ∑ j, w i j * (a j + a i)^2) ≤ ρ * ∑ i, a i^2 := by
  calc
    _ ≤ ∑ i, ∑ j, (w i j * (2 * a j^2) + w i j * (2 * a i^2)) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a i - a j)]) (hw i j)
    _ = _ := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (f := fun i j => w i j * (2 * a j^2))]
      simp_rw [← sum_mul, hcol, hrow, ← mul_sum]
      ring

/-- The square of the level-set variation is bounded by the original energy
times the weighted second moment. -/
theorem finiteSquareVariation_sq_le (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    {ρ : ℝ} (hrow : ∀ i, ∑ j, w i j = ρ / 4) (hcol : ∀ j, ∑ i, w i j = ρ / 4)
    (a : ι → ℝ) : finiteSquareVariation w a ^ 2 ≤ finiteWeightedEnergy w a * (ρ * ∑ i, a i ^ 2) := by
  have cs := sum_sq_le_sum_mul_sum_of_sq_eq_mul (univ : Finset (ι × ι))
    (r := fun p => w p.1 p.2 * |a p.2 ^ 2 - a p.1 ^ 2|)
    (f := fun p => w p.1 p.2 * (a p.2 - a p.1)^2)
    (g := fun p => w p.1 p.2 * (a p.2 + a p.1)^2)
    (fun p _ => mul_nonneg (hw _ _) (sq_nonneg _))
    (fun p _ => mul_nonneg (hw _ _) (sq_nonneg _))
    (by intro p _; rw [mul_pow, sq_abs]; ring)
  simp only [Fintype.sum_prod_type] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left (marginal w hw hrow hcol a)
    (finiteWeightedEnergy_nonneg w hw a))

theorem finiteWeightedEnergy_positive_levels_integrable (w : ι → ι → ℝ) (a : ι → ℝ) :
    Integrable (fun s => finiteWeightedEnergy w (fun i => positiveSpectralStep s (a i ^ 2))) := by
  unfold finiteWeightedEnergy
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (positiveSpectralStep_sub_sq_integrable (sq_nonneg (a i)) (sq_nonneg (a j))).const_mul (w i j)

theorem finiteWeightedEnergy_positive_levels_integral (w : ι → ι → ℝ) (a : ι → ℝ) :
    (∫ s, finiteWeightedEnergy w (fun i => positiveSpectralStep s (a i ^ 2))) =
      finiteSquareVariation w a := by
  have ok (i j : ι) :=
    (positiveSpectralStep_sub_sq_integrable (sq_nonneg (a i)) (sq_nonneg (a j))).const_mul (w i j)
  unfold finiteWeightedEnergy finiteSquareVariation
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => ok i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => ok i j)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, positiveSpectralStep_sub_sq_integral (sq_nonneg _) (sq_nonneg _)]

theorem weighted_spectralStep_intervalIntegrable (a b : ℝ) (c x y : ι → ℝ) :
    IntervalIntegrable (fun s => ∑ i, c i * (spectralStep s (y i) - spectralStep s (x i)) ^ 2)
      volume a b := by
  apply Integrable.intervalIntegrable
  exact integrable_finset_sum _ fun i _ =>
    (spectralStep_sq_sub_integrable (x i) (y i)).const_mul (c i)

end MIPStar.Connes.MatrixSupport
