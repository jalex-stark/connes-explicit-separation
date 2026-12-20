import Connes.GapFormal.RampInterval

/-! First and mixed square moments of the clipped power in costramp.tex. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1200000

variable {x y u : ℝ}

open intervalIntegral

/-- Join two adjacent integrals of a continuous function (sec:ramp). -/
lemma join {a b c : ℝ} {f : ℝ → ℝ} (h : Continuous f) :
    (∫ u in a..b, f u) + (∫ u in b..c, f u) = ∫ u in a..c, f u :=
  integral_add_adjacent_intervals (h.intervalIntegrable ..) (h.intervalIntegrable ..)

/-- Evaluate the first moment of a clipped power (sec:ramp). -/
lemma first (h : 0 ≤ y) :
    (∫ u in (0:ℝ)..1, volumeWeight u * wave y u) = (37/32)*y^10 := by
  have p := (knot_pos h).le
  have l := knot_le h
  have c := continuous_w h
  have d := continuous_r h
  have a := section_cost le_rfl p l c d fun _ z => rising h z.1 z.2
  have b := section_cost p l le_rfl c d fun _ z => flat h z.1.le
  rw [value_knot h,wave_zero,mul_zero] at a
  rw [value_knot h,show radius 1 = 0 by norm_num [radius],zero_mul] at b
  rw [← join (b := knot y) c]
  linarith

/-- Compute the mixed boundary contribution at the two transition points (sec:ramp). -/
lemma knots (p : 0 ≤ y) (h : y ≤ x) :
    radius (knot x) * (wave x (knot x) * wave y (knot x)) = x^10*(y/x)^74 ∧
    radius (knot y) * (wave x (knot y) * wave y (knot y)) = y^10 := by
  have l := knot_anti p h
  have q := p.trans h
  rcases q.eq_or_lt with a|a
  · have : y = 0 := by linarith
    simp [this,← a,zero_wave]
  rw [← mul_assoc,value_knot q,unsat p l,sat a l,one_mul,value_knot p]
  have e : y*knot x/(1-knot x) = y/x := by
    have g : (1:ℝ)+x ≠ 0 := by positivity
    unfold knot
    rw [show 1-1/(1+x)=x/(1+x) by field_simp; ring]
    field_simp
  rw [e]
  exact ⟨rfl,rfl⟩

/-- The mixed weighted integrand is continuous (sec:ramp). -/
lemma continuous_pair (p : 0 ≤ x) (q : 0 ≤ y) :
    Continuous (fun u => volumeWeight u * (wave x u * wave y u)) := by
  simp_rw [← mul_assoc]
  exact (continuous_w p).mul (continuous_wave q)

#print axioms first
#print axioms knots
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
