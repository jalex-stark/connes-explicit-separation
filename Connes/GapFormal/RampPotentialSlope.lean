import Connes.GapFormal.RampPotential

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Differentiate and then
integrate the paper's explicit scalar primitive, including both endpoints. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Set MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1200000

open Bill intervalIntegral
variable {f : ℝ → ℝ} {η x : ℝ}

/-- The derivative of the explicit primitive on the open interval in
eq:scalederivative. The negative power cancels before division by x. -/
lemma potential_diff (w : ContinuousOn (potentialWeight f) (Icc (0:ℝ) 1))
    (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (potential f) (potentialSlope f x) x := by
  have l := w.mono (Ioo_subset_Icc_self : Ioo (0:ℝ) 1 ⊆ Icc (0:ℝ) 1)
  have d := integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable_of_Icc hx.1.le
      (w.mono (Icc_subset_Icc_right hx.2.le)))
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo l x hx)
    (l.continuousAt (isOpen_Ioo.mem_nhds hx))
  have k := Real.hasDerivAt_rpow_const (p := powerRatio) (Or.inl hx.1.ne')
  apply (k.mul d).congr_deriv
  have a : x^powerRatio * x^(-1-powerRatio) = x⁻¹ := by
    rw [← Real.rpow_add hx.1,show powerRatio + (-1-powerRatio) = -1 by ring,
      Real.rpow_neg_one]
  rw [Real.rpow_sub_one hx.1.ne',potentialWeight,mul_left_comm (x^powerRatio) (f x),
    a,potentialSlope,potential]
  have xp := hx.1
  field_simp
  ring

/-- The continuous derivative integrates to the chosen primitive at every
spectral value including the knots in eq:scalederivative. -/
theorem potential_integral (c : ContinuousOn f (Icc (0:ℝ) 1)) (pos : 0 < η)
    (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    potential f x = ∫ y in (0:ℝ)..x, potentialSlope f y := by
  have w := weight_cont c pos zero
  have sub : Icc 0 x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
  have d (u : ℝ) (hu : u ∈ Ioo (0:ℝ) x) :=
    potential_diff w (show u ∈ Ioo (0:ℝ) 1 from ⟨hu.1,hu.2.trans_le hx.2⟩)
  rw [integral_eq_sub_of_hasDerivAt_of_le hx.1 ((potential_cont w).mono sub) d
    (ContinuousOn.intervalIntegrable_of_Icc hx.1 ((slope_cont c pos zero).mono sub)),
    potential_zero zero ⟨le_rfl,pos.le⟩,sub_zero]

/-- The first-order equation in eq:scalederivative holds at zero as well. -/
lemma potential_equation (pos : 0 < η) (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) (x : ℝ) :
    f x = x*potentialSlope f x - powerRatio*potential f x := by
  by_cases h : x = 0
  · subst x
    have e : (0:ℝ) ∈ Icc 0 η := ⟨le_rfl,pos.le⟩
    rw [zero 0 e,potential_zero zero e,zero_mul,mul_zero,sub_zero]
  · rw [potentialSlope,mul_div_cancel₀ _ h,add_sub_cancel_right]

#print axioms potential_integral
#print axioms potential_equation
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
