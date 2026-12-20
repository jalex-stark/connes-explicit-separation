import Connes.GapFormal.RampLimit
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Uniformly approximate
the derivative and integrate to recover the anchored primitive. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Set MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1200000

open Finset (range sum_range_succ range_zero sum_empty)
open intervalIntegral Penalty Bill

/-- Real derivatives and the initial value of polynomial primitives in eq:scalederivative. -/
lemma primitive_calculus {p q : ℝ → ℝ} (r : Primitive p q) :
    p 0 = 0 ∧ Continuous q ∧ ∀ x, HasDerivAt p (q x) x := by
  induction r with
  | nil => exact ⟨rfl,continuous_const,fun x => hasDerivAt_const x 0⟩
  | cons n a _ ih =>
    refine ⟨by simp [ih.1],?_,?_⟩
    · exact (continuous_const.mul (continuous_id'.pow n)).add ih.2.1
    intro x
    apply ((((hasDerivAt_id' x).fun_pow (n+1)).const_mul a).add (ih.2.2 x)).congr_deriv
    simp only [Nat.add_sub_cancel,mul_one,mul_assoc]

/-- Termwise integration for the polynomial case of eq:scalederivative. -/
lemma primitive_integral {p q : ℝ → ℝ} (r : Primitive p q) (x : ℝ) :
    p x = ∫ y in (0:ℝ)..x, q y := by
  obtain ⟨l,c,d⟩ := primitive_calculus r
  rw [integral_eq_sub_of_hasDerivAt (fun y _ => d y) (c.intervalIntegrable 0 x),l,sub_zero]

/-- Integrate coefficients starting at zero, exactly the polynomial format
used in the matrix differential calculation for eq:scalederivative. -/
lemma sum_primitive (c : ℕ → ℝ) (n : ℕ) :
    ∃ p, Primitive p (fun x => ∑ i ∈ range n, c i * x^i) := by
  induction n with
  | zero =>
    simp only [range_zero,sum_empty]
    exact ⟨_,Primitive.nil⟩
  | succ n ih =>
    obtain ⟨p,h⟩ := ih
    have k := Primitive.cons n (c n / ((n+1:ℕ):ℝ)) h
    rw [div_mul_cancel₀ _ (by positivity : ((n+1:ℕ):ℝ) ≠ 0)] at k
    simp_rw [sum_range_succ,add_comm _ (c n * _)]
    exact ⟨_,k⟩

/-- Approximate the derivative uniformly, as in the proof of eq:scalederivative. -/
theorem approximate_derivative {q : ℝ → ℝ} (c : ContinuousOn q (Icc (0:ℝ) 1)) (n : ℕ) :
    ∃ p r, Primitive p r ∧ ∀ x ∈ Icc (0:ℝ) 1, |r x - q x| ≤ tolerance n := by
  obtain ⟨s,hs⟩ := exists_polynomial_near_of_continuousOn 0 1 q c (tolerance n)
    (by unfold tolerance; positivity)
  obtain ⟨p,k⟩ := sum_primitive s.coeff (s.natDegree+1)
  refine ⟨p,_,k,fun x hx => ?_⟩
  simpa only [Polynomial.eval_eq_sum_range] using (hs x hx).le

/-- In eq:scalederivative the primitive error must vanish at least linearly
at zero for the weighted soft cutoff to pay it. -/
lemma primitive_error {p r b q : ℝ → ℝ} {ε : ℝ} (d : Primitive p r)
    (c : ContinuousOn q (Icc (0:ℝ) 1))
    (e : ∀ x ∈ Icc (0:ℝ) 1, b x = ∫ y in (0:ℝ)..x, q y)
    (h : ∀ x ∈ Icc (0:ℝ) 1, |r x - q x| ≤ ε)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |p x - b x| ≤ ε * x := by
  have k : Icc 0 x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
  rw [primitive_integral d,e x hx,← integral_sub
    ((primitive_calculus d).2.1.intervalIntegrable 0 x)
    (ContinuousOn.intervalIntegrable_of_Icc hx.1 (c.mono k))]
  have l : ∀ y ∈ uIoc 0 x, ‖r y - q y‖ ≤ ε := by
    rw [uIoc_of_le hx.1]
    intro y hy
    rw [Real.norm_eq_abs]
    exact h y (k (Ioc_subset_Icc_self hy))
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hx.1] using
    intervalIntegral.norm_integral_le_of_norm_le_const (f := fun y => r y - q y) l

#print axioms approximate_derivative
#print axioms primitive_error
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
