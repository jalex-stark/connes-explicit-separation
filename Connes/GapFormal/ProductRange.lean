import Connes.GapFormal.ScalarRule

/-! Dinur/paper/costmoving.tex eq:ext. With the product fixed, the
sum ranges from twice its square root to one plus the product. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Real
set_option maxHeartbeats 800000

/-- Parameterize two spectral values by the square root of their product and a unit-interval sum
parameter (eq:ext). -/
theorem sum_product_range {p q : ℝ} (hp : 0 < p) (hu : p ≤ 1)
    (hq : 0 < q) (hv : q ≤ 1) :
    ∃ x w : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ w ∧ w ≤ 1 ∧
      p+q = 2*x+(1-x)^2*w ∧ p*q = x^2 := by
  let x := √(p*q)
  have hx : 0 ≤ x := sqrt_nonneg _
  have hz : x^2 = p*q := sq_sqrt (by positivity)
  have he : x ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [hz,one_pow]
    exact mul_le_one₀ hu hq.le hv
  have ht : 2*x ≤ p+q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hz]
    linarith only [sq_nonneg (p-q)]
  have hj : p+q-2*x ≤ (1-x)^2 := by
    linarith only [hz,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
  rcases he.eq_or_lt with h|h
  · refine ⟨x,0,hx,he,le_rfl,zero_le_one,?_,hz.symm⟩
    rw [h] at hj
    linarith
  · have hk := pow_pos (sub_pos.mpr h) 2
    refine ⟨x,(p+q-2*x)/(1-x)^2,hx,he,div_nonneg (sub_nonneg.mpr ht) hk.le,
      (div_le_one hk).mpr hj,?_,hz.symm⟩
    rw [mul_div_cancel₀ _ hk.ne']
    ring

/-- Parameterize either side by the unit interval, including the join (eq:ext). -/
theorem split_unit {h x : ℝ} (h₁ : 0 < h) (h₂ : h < 1)
    (hx : 0 ≤ x) (hu : x ≤ 1) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ (x = h*u ∨ x = h+(1-h)*u) := by
  rcases le_total x h with e|e
  · exact ⟨x/h,div_nonneg hx h₁.le,(div_le_one h₁).mpr e,
      Or.inl (mul_div_cancel₀ _ h₁.ne').symm⟩
  · have hp := sub_pos.mpr h₂
    refine ⟨(x-h)/(1-h),div_nonneg (sub_nonneg.mpr e) hp.le,
      (div_le_one hp).mpr (by linarith),Or.inr ?_⟩
    rw [mul_div_cancel₀ _ hp.ne']
    ring

#print axioms sum_product_range
#print axioms split_unit
end MIPStar.GapFormal.Moving
