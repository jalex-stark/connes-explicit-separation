import Connes.GapFormal.RampMass

/-! costramp.tex. Mixed second moment computed at three intervals. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1200000

variable {x y u : ℝ}

/-- Mixed second moment of the clipped powers (sec:ramp). -/
def mixed (x y : ℝ) := ∫ u in (0:ℝ)..1, volumeWeight u * (wave x u * wave y u)

/-- The mixed moment is symmetric (sec:ramp). -/
lemma mixed_comm (x y : ℝ) : mixed x y = mixed y x := by
  unfold mixed
  simp_rw [mul_comm (wave x _) (wave y _)]

/-- Evaluate the mixed moment by splitting at the two transitions (sec:ramp). -/
lemma second (p : 0 ≤ y) (h : y ≤ x) :
    mixed x y = 37/32*y^10 - (5/32-5/69)*(x^10*(y/x)^74) := by
  have q := p.trans h
  have a := (knot_pos q).le
  have b := knot_anti p h
  have l := knot_le p
  have c := continuous_pair q p
  have d : Continuous (fun u => radius u * (wave x u * wave y u)) := by
    simp_rw [← mul_assoc]
    exact (continuous_r q).mul (continuous_wave p)
  have i := section_cost le_rfl a (knot_le q) c d fun _ z =>
    (rising q z.1 z.2).mul (rising p z.1 (z.2.trans_le b))
  have j := section_cost a b l c d fun _ z =>
    (flat q z.1.le).mul (rising p (a.trans_lt z.1) z.2)
  have k := section_cost (knot_pos p).le l le_rfl c d fun _ z =>
    (flat q (b.trans z.1.le)).mul (flat p z.1.le)
  obtain ⟨m,n⟩ := knots p h
  rw [m,wave_zero,zero_mul,mul_zero] at i
  rw [m,n] at j
  rw [n,show radius 1 = 0 by norm_num [radius],zero_mul] at k
  rw [mixed,← join (b := knot y) c,← join (a := 0) (b := knot x) c]
  linarith

/-- Evaluate the second moment for equal coordinates (sec:ramp). -/
lemma same (p : 0 ≤ y) : mixed y y = 74/69*y^10 := by
  rw [second p le_rfl]
  rcases p.eq_or_lt with a|a
  · simp [← a]
  rw [div_self a.ne']
  ring

#print axioms second
#print axioms same
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
