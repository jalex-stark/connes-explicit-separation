import Connes.Phase3Obstruction.Wide
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Vary the lower support of the threshold separately at each cut.
The integral of min(t,1-t) substitutes for the original interval length.
Its value is evaluated here on either side of 1/2.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Finset MeasureTheory
open Set (Icc)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 720000
set_option maxRecDepth 12000

noncomputable def shade (t : ℝ) := min t (1-t)
noncomputable def area (a : ℝ) :=
  if a < 1/2 then 1/4 - a^2/2 - 1/20000 else (1-a)^2/2 - 1/20000

theorem shadeContinuous : Continuous shade := by unfold shade; fun_prop

theorem shadeIntegral {a : ℝ} (ha : a < 99/100) :
    (∫ t in a..99/100, shade t) = area a := by
  have up (u : ℝ) (hu : 1/2 ≤ u) (hu' : u ≤ 99/100) :
      (∫ t in u..99/100, shade t) = (1-u)^2/2 - 1/20000 := by
    have eq : (∫ t in u..99/100, shade t) = ∫ t in u..99/100, 1-t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hu'] at ht
      exact min_eq_right (by linarith only [ht.1,hu])
    rw [eq,intervalIntegral.integral_sub intervalIntegrable_const
          ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _),intervalIntegral.integral_const]
    change ((99/100:ℝ)-u) • (1:ℝ) - (∫ t in u..99/100, t) = _
    rw [integral_id,smul_eq_mul]
    ring
  unfold area
  split
  · rename_i h
    have eq : (∫ t in a..1/2, shade t) = ∫ t in a..1/2, t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le h.le] at ht
      exact min_eq_left (by linarith only [ht.2])
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (shadeContinuous.intervalIntegrable a (1/2)) (shadeContinuous.intervalIntegrable _ _),eq,
      integral_id, up (1/2) le_rfl (by norm_num)]
    ring
  · rename_i h
    exact up a (le_of_not_gt h) ha.le

theorem shadeSelect {a K : ℝ} (ha : 1/100 ≤ a) (hu : a < 99/100)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a (99/100))
    (hb : (∫ t in a..99/100, shade t * f t) ≤ area a * K) :
    ∃ t ∈ Icc a (99/100), f t ≤ K := by
  have iv := hf.continuousOn_mul shadeContinuous.continuousOn
  have iw := (shadeContinuous.intervalIntegrable a (99/100) (μ:=volume)).mul_const K
  obtain ⟨t,ht,he⟩ := exists_le_intervalIntegral_average hu (iv.sub iw)
  rw [intervalIntegral.integral_sub iv iw,intervalIntegral.integral_mul_const,shadeIntegral hu] at he
  have ht' : 0 < shade t := lt_min (lt_of_lt_of_le (by norm_num) (ha.trans ht.1))
    (by linarith only [ht.2])
  exact ⟨t,ht,(mul_le_mul_iff_right₀ ht').mp (sub_nonpos.mp (he.trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) (sub_nonneg.mpr hu.le))))⟩

variable {d h : ℕ} [NeZero h] {X P : CMatrix d} {r s a : ℝ}

theorem shadeCut (U : Fin h → UnitaryMatrix d) (hp : IsStarProjection P) (hx : 0 ≤ X)
    (hr : Real.sqrt (cost U X) ≤ r) (hs : 1000*r ≤ s) (hm : hsNorm (P-X) ≤ s)
    (ha : 1/100 ≤ a) (hu : a < 99/100) :
    ∃ Q : CMatrix d, IsStarProjection Q ∧ a • Q ≤ X ∧
      hsNorm (P-Q) ≤ 100*s ∧ area a * cost U Q ≤ 501/1000*r*s := by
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
  have hA : 0 < area a := by
    unfold area
    split <;> rename_i ht <;> nlinarith only [ha,hu,ht]
  obtain ⟨t,ht,he⟩ := shadeSelect (K:=501/1000*r*s/area a) ha hu
    (matrixSpectralCut_energy_intervalIntegrable hy U _ _) (by
      apply (wideIntegral hy hp U shadeContinuous
        (fun t _ => ⟨min_le_left _ _, min_le_right _ _⟩) hu.le).trans
      rw [mul_div_cancel₀ _ hA.ne']
      linarith only [hd,hr.2,mul_le_mul_of_nonneg_left hs hr.1])
  refine ⟨_,matrixSpectralCut_isStarProjection hy t,?_,?_,?_⟩
  · have p : 0 < t := lt_of_lt_of_le (by norm_num) (ha.trans ht.1)
    have b := smul_le_smul_of_nonneg_left (matrixSpectralCut_le_scaled hx p) p.le
    rw [smul_inv_smul₀ p.ne'] at b
    exact (smul_le_smul_of_nonneg_right ht.1 (matrixSpectralCut_isStarProjection hy t).nonneg).trans b
  · rw [hsNorm_sub_comm]
    exact (wideDistance hy hp (ha.trans ht.1) ht.2).trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  · rw [cost_egy,mul_comm]
    exact (le_div_iff₀ hA).mp he

#print axioms shadeCut
end MIPStar.Connes.Phase3Obstruction
