import Connes.GapFormal.RampDomain

/-! Endpoint extensions of the weighted cutoff in costscaleprice.tex. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1200000

variable {x y u : ℝ}

/-- The clipped power is continuous including the endpoints (sec:scaleprice). -/
lemma continuous_wave (h : 0 ≤ y) : Continuous (wave y) := by
  rcases h.eq_or_lt with a|a
  · simp only [← a,show wave 0 = fun _ => 0 from funext zero_wave,continuous_const]
  exact Continuous.pow (Continuous.div (by fun_prop) (by fun_prop)
    (fun u => (denom a u).ne')) _

/-- Cancel the powers introduced by the change of scale (sec:scaleprice). -/
private lemma cancel_wave (z w u : ℝ) {m n : ℕ} (p : 0 < n)
    (h : m + n = 74) :
    z/u^m*(y*u/w)^74 = z*y^74*u^n/w^74 := by
  by_cases hu : u = 0
  · simp [hu,zero_pow p.ne']
  rw [div_pow,mul_pow,show u^74 = u^m*u^n by rw [← pow_add,h]]
  rw [div_mul_div_comm,← div_div]; field_simp

/-- The cutoff times the volume density is continuous (sec:scaleprice). -/
lemma continuous_w (h : 0 ≤ y) : Continuous (fun u => volumeWeight u * wave y u) := by
  rcases h.eq_or_lt with a|a
  · simp only [← a,zero_wave,mul_zero,continuous_const]
  unfold volumeWeight wave
  simp_rw [cancel_wave (y := y) (m := 11) (n := 63) _ _ _ (by decide) rfl]
  exact Continuous.div (by fun_prop) (by fun_prop) fun u => pow_ne_zero _ (denom a u).ne'

/-- The cutoff times the squared scale is continuous (sec:scaleprice). -/
lemma continuous_r (h : 0 ≤ y) : Continuous (fun u => radius u * wave y u) := by
  rcases h.eq_or_lt with a|a
  · simp only [← a,zero_wave,mul_zero,continuous_const]
  unfold radius wave
  simp_rw [cancel_wave (y := y) (m := 10) (n := 64) _ _ _ (by decide) rfl]
  exact Continuous.div (by fun_prop) (by fun_prop) fun u => pow_ne_zero _ (denom a u).ne'

#print axioms continuous_w
#print axioms continuous_r
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
