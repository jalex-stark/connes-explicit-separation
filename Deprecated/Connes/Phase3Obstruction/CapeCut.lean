import Deprecated.Connes.Phase3Obstruction.CapeDensity

/-! Select the projection using the sum of the energy and the
unused charges. The latter enter linearly and need no uniform
comparison at individual thresholds. -/
namespace MIPStar.Connes.Phase3Obstruction.Cape
open AltPort Crown Weighted MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 840000
set_option maxRecDepth 16000
variable {d h : ℕ} [NeZero h] {X P : CMatrix d} {r s c : ℝ}

theorem cut (U : Fin h → UnitaryMatrix d) (hp : IsStarProjection P) (hx : 0 ≤ X)
    (hr : Real.sqrt (cost U X) ≤ r) (hs : 1000*r ≤ s) (hm : hsNorm (P-X) ≤ s)
    (hc : 1/100 ≤ c) (hu : c ≤ 1/2)
    (p : CMatrix d →ₗ[ℝ] ℝ) (hpos : ∀ Y, 0 ≤ Y → 0 ≤ p Y) (f w : ℝ) :
    ∃ Q : CMatrix d, IsStarProjection Q ∧ hsNorm (P-Q) ≤ 100*s ∧
      mass c * (cost U Q * w^2 + p Q * f^2) ≤ 501/1000*r*s*w^2 + c*p X*f^2 := by
  rw [hsNorm_sub_comm] at hm
  rw [cost_egy,Real.sqrt_le_iff] at hr
  have hy := hx.isSelfAdjoint.isHermitian
  have h₀ := (hsNorm_nonneg _).trans hm
  have h₁ := hr.1
  have hd : Real.sqrt (hsNorm (X-P)^2/4 * matrixCoordinateEnergy U X) ≤ s/2*r := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,(mul_le_mul (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (hsNorm_nonneg _) hm 2) (by norm_num)) hr.2
      (matrixCoordinateEnergy_nonneg _ _) (by positivity)).trans_eq (by ring)⟩
  have hA : 0 < mass c := by
    unfold mass
    nlinarith only [hc,hu]
  let E := fun t => matrixCoordinateEnergy U (matrixSpectralCut X t)
  let L := fun t => p (matrixSpectralCut X t)
  have e : (∫ t in (1/100:ℝ)..99/100, density c t * E t) ≤ 501/1000*r*s := by
    apply (wideIntegral hy hp U (continuousDensity c)
      (fun t _ => ⟨(min_le_left _ _).trans (min_le_left _ _),
       (min_le_left _ _).trans (min_le_right _ _)⟩) (by norm_num)).trans
    linarith only [hd,hr.2,mul_le_mul_of_nonneg_left hs hr.1]
  have l : (∫ t in (1/100:ℝ)..99/100, density c t * L t) ≤ c*p X := pay p hpos hx hc
  have i : IntervalIntegrable E volume (1/100) (99/100) :=
    matrixSpectralCut_energy_intervalIntegrable hy U _ _
  have j : IntervalIntegrable L volume (1/100) (99/100) := (segment p hpos hx).1
  have v := i.continuousOn_mul (continuousDensity c).continuousOn
  have u := j.continuousOn_mul (continuousDensity c).continuousOn
  obtain ⟨t,ht,he⟩ := select (K:=(501/1000*r*s*w^2 + c*p X*f^2)/mass c) hc hu
    ((i.mul_const (w^2)).add (j.mul_const (f^2))) (by
      simp only [Pi.add_apply,mul_add,←mul_assoc]
      rw [mul_div_cancel₀ _ hA.ne',intervalIntegral.integral_add (v.mul_const _) (u.mul_const _),
        intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const]
      exact add_le_add (mul_le_mul_of_nonneg_right e (sq_nonneg _))
        (mul_le_mul_of_nonneg_right l (sq_nonneg _)))
  refine ⟨_,matrixSpectralCut_isStarProjection hy t,?_,?_⟩
  · rw [hsNorm_sub_comm]
    exact (wideDistance hy hp ht.1 ht.2).trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  · rw [cost_egy]
    exact (le_div_iff₀' hA).mp he

#print axioms cut
end MIPStar.Connes.Phase3Obstruction.Cape
