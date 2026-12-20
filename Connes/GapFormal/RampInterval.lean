import Connes.GapFormal.RampContinuous
import Connes.GapFormal.RampDerivative

/-! A single interval of the integral in Dinur/paper/costramp.tex,
with a constant number of unsaturated factors. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1200000

variable {x y u : ℝ}

open intervalIntegral

/-- Right derivative law for a product with a fixed number of rising factors (sec:ramp). -/
def Rate (f : ℝ → ℝ) (n u : ℝ) :=
  HasDerivWithinAt f (n * speed u * f u) (Ioi u) u

/-- An unsaturated factor contributes one unit of speed (sec:ramp). -/
lemma rising (h : 0 ≤ y) (p : 0 < u) (q : u < knot y) : Rate (wave y) 1 u := by
  rw [Rate,one_mul]
  exact (du h p (q.trans_le (knot_le h)) q).hasDerivWithinAt

/-- A saturated factor contributes no speed (sec:ramp). -/
lemma flat (h : 0 ≤ y) (l : knot y ≤ u) : Rate (wave y) 0 u := by
  rw [Rate,zero_mul,zero_mul]
  rcases h.eq_or_lt with a|a
  · rw [← a,show wave 0 = fun _ => 0 from funext zero_wave]
    exact hasDerivWithinAt_const u (Ioi u) _
  exact ds a l

/-- Rates add under multiplication (sec:ramp). -/
lemma Rate.mul {f g : ℝ → ℝ} {a b : ℝ} (h : Rate f a u) (k : Rate g b u) :
    Rate (fun x => f x * g x) (a+b) u := by
  unfold Rate at *
  exact (h.mul k).congr_deriv (by ring)

/-- Integrate the weighted product on an interval with constant rate (sec:ramp). -/
lemma section_cost {a b n : ℝ} {f : ℝ → ℝ} (s : 0 ≤ a) (l : a ≤ b) (r : b ≤ 1)
    (hc : Continuous (fun u => volumeWeight u * f u))
    (hr : Continuous (fun u => radius u * f u))
    (d : ∀ u ∈ Ioo a b, Rate f n u) :
    (n*(37/5)-1)*(∫ u in a..b, volumeWeight u * f u) =
      radius b * f b - radius a * f a := by
  rw [← intervalIntegral.integral_const_mul]
  apply integral_eq_sub_of_hasDeriv_right_of_le_real l hr.continuousOn
  · intro u hu
    have p := s.trans_lt hu.1
    have t := hu.2.trans_le r
    have m := d u hu
    unfold Rate at m
    apply ((dr p).hasDerivWithinAt.mul m).congr_deriv
    linear_combination n * f u * rs p t
  exact (continuous_const.mul hc).continuousOn.integrableOn_Icc

/-- Evaluate squared scale at the transition point (sec:ramp). -/
lemma at_knot (h : 0 ≤ y) : radius (knot y) = y^10 := by
  unfold radius knot
  rw [← div_pow]
  congr 1
  field_simp
  ring

/-- Evaluate the weighted cutoff at its transition point (sec:ramp). -/
lemma value_knot (h : 0 ≤ y) : radius (knot y) * wave y (knot y) = y^10 := by
  rw [at_knot h]
  rcases h.eq_or_lt with a|a
  · simp [← a]
  rw [sat a le_rfl,mul_one]

#print axioms section_cost
#print axioms value_knot
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
