import Connes.Phase3Obstruction.PrismArea

/-! Select the projection using the sum of the energy and the
unused charges. The latter enter linearly and need no uniform
comparison at individual thresholds. -/
namespace MIPStar.Connes.Phase3Obstruction.Prism
open AltPort Crown Weighted MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 840000
set_option maxRecDepth 16000
variable {d : ℕ} {B : Base d} {X P : CMatrix d} {r s c : ℝ}

theorem cut (hp : IsStarProjection P) (hx : 0 ≤ X)
    (hr : Real.sqrt (energy B X) ≤ r) (hl : Real.sqrt (cost B.H X) ≤ r/300) (hs : 1000*r ≤ s) (hm : hsNorm (P-X) ≤ s)
    (hc : 1/100 ≤ c) (hu : c ≤ 1/4)
    (p : CMatrix d →ₗ[ℝ] ℝ) (hpos : ∀ Y, 0 ≤ Y → 0 ≤ p Y) (f w : ℝ) :
    ∃ Q : CMatrix d, IsStarProjection Q ∧ hsNorm (P-Q) ≤ 100*s ∧
      mass c * (energy B Q * w^2 + p Q * f^2) ≤ 502/1000*r*s*w^2 + c*p X*f^2 := by
  have hy := hx.isSelfAdjoint.isHermitian
  have hA : 0 < mass c := by
    unfold mass
    nlinarith only [hc,hu]
  let L := fun t => p (matrixSpectralCut X t)
  obtain ⟨i,e⟩ := together hp hx hr hl hs hm c
  have l : (∫ t in (1/100:ℝ)..99/100, density c t * L t) ≤ c*p X := pay p hpos hx hc hu
  have j : IntervalIntegrable L volume (1/100) (99/100) := (Cape.segment p hpos hx).1
  have v := i.continuousOn_mul (continuousDensity c).continuousOn
  have u := j.continuousOn_mul (continuousDensity c).continuousOn
  obtain ⟨t,ht,he⟩ := select (K:=(502/1000*r*s*w^2 + c*p X*f^2)/mass c) hc hu
    ((i.mul_const (w^2)).add (j.mul_const (f^2))) (by
      simp only [mul_add,←mul_assoc]
      rw [mul_div_cancel₀ _ hA.ne',intervalIntegral.integral_add (v.mul_const _) (u.mul_const _),
        intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const]
      exact add_le_add (mul_le_mul_of_nonneg_right e (sq_nonneg _))
        (mul_le_mul_of_nonneg_right l (sq_nonneg _)))
  refine ⟨_,matrixSpectralCut_isStarProjection hy t,?_,?_⟩
  · rw [hsNorm_sub_comm] at hm ⊢
    exact (wideDistance hy hp ht.1 ht.2).trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  · exact (le_div_iff₀' hA).mp he

#print axioms cut
end MIPStar.Connes.Phase3Obstruction.Prism
