import Connes.GapFormal.RampCutoffIdentity

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. The scalar integrating factor
compares a polynomial lower test with the true potential at one. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Set MeasureTheory Filter Bill Penalty Channel.Fee
open scoped Topology
set_option maxHeartbeats 1400000

open intervalIntegral

/-- Division by the initial factor gives a continuous polynomial, including at
zero. This is the boundary condition for the scalar use of eq:scalederivative. -/
lemma factor_primitive {p q : ℝ → ℝ} (k : Primitive p q) :
    ∃ r : ℝ → ℝ, Continuous r ∧ ∀ x, p x = x*r x := by
  induction k with
  | nil => exact ⟨fun _ => 0,continuous_const,fun x => (mul_zero x).symm⟩
  | cons n c _ ih =>
    obtain ⟨r,a,b⟩ := ih
    refine ⟨fun x => c*x^n + r x,by fun_prop,fun x => ?_⟩
    simp only [b x,pow_succ]
    ring

/-- The integrating factor is singular by itself. The product in
eq:scalederivative is continuous since 1 − 2/t is positive. -/
lemma normalized_cont {p q : ℝ → ℝ} (k : Primitive p q) :
    ContinuousOn (fun x : ℝ => x^(-powerRatio)*p x) (Icc 0 1) := by
  obtain ⟨r,a,b⟩ := factor_primitive k
  have pos : 0 < -powerRatio + 1 := by norm_num [powerRatio,t]
  have c : Continuous (fun x : ℝ => x^(-powerRatio+1)) :=
    Real.continuous_rpow_const pos.le
  refine (c.mul a).continuousOn.congr ?_
  intro x hx
  simp only [Pi.mul_apply,b x,← mul_assoc,Real.rpow_add_one' hx.1 pos.ne']

/-- A scalar Euler inequality in eq:scalederivative yields the required
comparison at one. Only the derivative of the polynomial needs a lower test. -/
theorem primitive_order {p q f : ℝ → ℝ} (k : Primitive p q)
    (w : ContinuousOn (potentialWeight f) (Icc (0:ℝ) 1))
    (s : ∀ x ∈ Icc (0:ℝ) 1, x*q x - powerRatio*p x ≤ f x) :
    p 1 ≤ potential f 1 := by
  let W := fun x => ∫ y in (0:ℝ)..x, potentialWeight f y
  let V := fun x : ℝ => x^(-powerRatio)*p x
  have a : ContinuousOn W (Icc 0 1) := by
    rw [← uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)]
    refine continuousOn_primitive_interval ?_
    rw [uIcc_of_le zero_le_one]
    exact w.integrableOn_Icc
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      ∃ d : ℝ, HasDerivAt (W - V) d x ∧ 0 ≤ d := by
    have l := w.mono (Ioo_subset_Icc_self : Ioo (0:ℝ) 1 ⊆ Icc (0:ℝ) 1)
    have d : HasDerivAt W (potentialWeight f x) x := integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc hx.1.le
        (w.mono (Icc_subset_Icc_right hx.2.le)))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo l x hx)
      (l.continuousAt (isOpen_Ioo.mem_nhds hx))
    have r := Real.hasDerivAt_rpow_const (p := -powerRatio) (Or.inl hx.1.ne')
    refine ⟨_,d.sub (r.mul ((primitive_calculus k).2.2 x)),?_⟩
    have e : x^(-powerRatio) = x^(-1-powerRatio)*x := by
      rw [← Real.rpow_add_one hx.1.ne',show -1-powerRatio+1 = -powerRatio by ring]
    have b := mul_nonneg (sub_nonneg.mpr (s x (Ioo_subset_Icc_self hx)))
      (Real.rpow_nonneg hx.1.le (-1-powerRatio))
    rw [potentialWeight,e,show -powerRatio-1 = -1-powerRatio by ring]
    linarith only [b]
  have m : MonotoneOn (W - V) (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (a.sub (normalized_cont k))
    · rw [interior_Icc]
      intro x hx
      obtain ⟨_,d,_⟩ := hd x hx
      exact d.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨_,d,b⟩ := hd x hx
      change 0 ≤ deriv (W - V) x
      rwa [d.deriv]
  have r := m (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [W,V,(primitive_calculus k).1,sub_nonneg,potential] using r

#print axioms normalized_cont
#print axioms primitive_order
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
