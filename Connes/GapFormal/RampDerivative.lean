import Connes.GapFormal.RampDomain
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Right derivatives for eq:scalederivative including all interior knots. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1200000

variable {x y u : ℝ}

/-- Contribution of the hard spectral cutoff (eq:scalederivative). -/
def flag (y u : ℝ) := if knot y ≤ u then (1:ℝ) else 0

/-- The squared scale has derivative equal to minus the volume density (eq:scalederivative). -/
lemma dr (p : 0 < u) : HasDerivAt radius (-volumeWeight u) u := by
  have d := hasDerivAt_id' u
  apply (((d.const_sub 1).fun_pow 10).fun_div (d.fun_pow 10)
    (pow_ne_zero _ p.ne')).congr_deriv
  unfold volumeWeight
  norm_num
  field_simp
  ring

/-- The product of squared scale and speed is a multiple of the volume density
(eq:scalederivative). -/
lemma rs (p : 0 < u) (r : u < 1) :
    radius u * speed u = 37/5 * volumeWeight u := by
  have h := sub_pos.mpr r
  unfold radius speed volumeWeight
  field_simp
  norm_num

/-- Differentiate the unsaturated cutoff (eq:scalederivative). -/
lemma du (h : 0 ≤ y) (p : 0 < u) (r : u < 1) (a : u < knot y) :
    HasDerivAt (wave y) (speed u * wave y u) u := by
  rw [unsat h a.le]
  have d := hasDerivAt_id' u
  have q := sub_pos.mpr r
  apply HasDerivAt.congr_of_eventuallyEq
    (f := fun z => (y*z/(1-z))^74) _ (by
      filter_upwards [gt_mem_nhds a] with z hz using unsat h hz.le)
  apply (((d.const_mul y).fun_div (d.const_sub 1) q.ne').fun_pow 74).congr_deriv
  norm_num [speed]
  rw [pow_succ _ 73]
  field_simp
  ring

/-- The saturated branch has zero right derivative (eq:scalederivative). -/
lemma ds (h : 0 < y) (a : knot y ≤ u) :
    HasDerivWithinAt (wave y) 0 (Ioi u) u := by
  apply (hasDerivWithinAt_const u (Ioi u) (1:ℝ)).congr_of_eventuallyEq _ (sat h a)
  filter_upwards [self_mem_nhdsWithin] with z hz using sat h (a.trans (le_of_lt hz))

/-- Express the right derivative using the saturation indicator (eq:scalederivative). -/
lemma dw (h : 0 ≤ y) (p : 0 < u) (r : u < 1) :
    HasDerivWithinAt (wave y) (speed u * (wave y u - flag y u)) (Ioi u) u := by
  unfold flag
  split_ifs with a
  · have l : 0 < y := h.lt_of_ne fun b => by
      simp only [← b,knot,add_zero,div_one] at a
      exact r.not_ge a
    rw [sat l a,sub_self,mul_zero]
    exact ds l a
  rw [sub_zero]
  exact (du h p r (lt_of_not_ge a)).hasDerivWithinAt

#print axioms dr
#print axioms rs
#print axioms dw
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
