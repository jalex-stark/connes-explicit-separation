import Connes.Phase3Obstruction.PrismPay

/-!
Estimate the two coarea terms separately. The price at the output of
the lamp heat makes the extra integral small even though the lamp term
has substantial weight in the next cycle.
-/
namespace MIPStar.Connes.Phase3Obstruction.Prism
open AltPort Crown Weighted MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 750000
set_option maxRecDepth 16000
variable {d h : ℕ} [NeZero h] {B : Base d} {X P : CMatrix d} {r s c : ℝ}

theorem coarea (U : Fin h → UnitaryMatrix d) (hp : IsStarProjection P) (hx : 0 ≤ X)
    (hr : Real.sqrt (cost U X) ≤ r) (hs : 1000*r ≤ s) (hm : hsNorm (P-X) ≤ s) (c : ℝ) :
    IntervalIntegrable (fun t => cost U (matrixSpectralCut X t)) volume (1/100) (99/100) ∧
    (∫ t in (1/100:ℝ)..99/100, density c t * cost U (matrixSpectralCut X t)) ≤ 501/1000*r*s := by
  simp only [cost_egy]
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
  refine ⟨matrixSpectralCut_energy_intervalIntegrable hy U _ _,?_⟩
  apply (wideIntegral hy hp U (continuousDensity c)
    (fun t _ => ⟨(min_le_left _ _).trans (min_le_left _ _),
     (min_le_left _ _).trans (min_le_right _ _)⟩) (by norm_num)).trans
  linarith only [hd,hr.2,mul_le_mul_of_nonneg_left hs hr.1]

theorem together (hp : IsStarProjection P) (hx : 0 ≤ X)
    (hr : Real.sqrt (energy B X) ≤ r) (hl : Real.sqrt (cost B.H X) ≤ r/300)
    (hs : 1000*r ≤ s) (hm : hsNorm (P-X) ≤ s) (c : ℝ) :
    IntervalIntegrable (fun t => energy B (matrixSpectralCut X t)) volume (1/100) (99/100) ∧
    (∫ t in (1/100:ℝ)..99/100, density c t * energy B (matrixSpectralCut X t)) ≤ 502/1000*r*s := by
  have h₀ := (Real.sqrt_nonneg _).trans hr
  have h₁ := (hsNorm_nonneg _).trans hm
  obtain ⟨i,e⟩ := coarea B.G hp hx ((Real.sqrt_le_sqrt (bound B X).1).trans hr) hs hm c
  obtain ⟨j,l⟩ := coarea B.H hp hx hl (by linarith only [hs,h₀]) hm c
  refine ⟨i.add (j.const_mul (5/9)),?_⟩
  have v := i.continuousOn_mul (continuousDensity c).continuousOn
  have u := j.continuousOn_mul (continuousDensity c).continuousOn
  simp only [energy,mul_add,mul_left_comm (density c _) (5/9)]
  rw [intervalIntegral.integral_add v (u.const_mul _),
    intervalIntegral.integral_const_mul (5/9:ℝ)]
  linarith only [e,l,mul_nonneg h₀ h₁]

#print axioms together
end MIPStar.Connes.Phase3Obstruction.Prism
