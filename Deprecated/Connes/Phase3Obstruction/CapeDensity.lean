import Connes.Phase3Obstruction.CapeLayer
import Deprecated.Connes.Phase3Obstruction.BriskShade

/-! The integral of the clipped triangular density controls the two
costs of a recut. The same density is bounded above by c when applied
to the positive linear charge. -/
namespace MIPStar.Connes.Phase3Obstruction.Cape
open AltPort Crown Weighted MeasureTheory
open Set (Icc)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 790000

noncomputable def density (c t : ℝ) := min (shade t) c
noncomputable def mass (c : ℝ) := c*(1-c)-1/10000

variable {c : ℝ}

theorem continuousDensity (c : ℝ) : Continuous (density c) :=
  shadeContinuous.min continuous_const

theorem integrate (hc : 1/100 ≤ c) (hu : c ≤ 1/2) :
    (∫ t in (1/100:ℝ)..99/100, density c t) = mass c := by
  have l : (∫ t in (1/100:ℝ)..c, density c t) = ∫ t in (1/100:ℝ)..c, t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hc] at ht
    exact (min_eq_left (show shade t ≤ c from (min_le_left _ _).trans ht.2)).trans
      (min_eq_left (by linarith only [ht.2,hu]))
  have m : (∫ t in c..1-c, density c t) = ∫ _t in c..1-c, c := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith only [hu] : c ≤ 1-c)] at ht
    exact min_eq_right (le_min ht.1 (by linarith only [ht.2]))
  have u : (∫ t in (1-c)..99/100, density c t) = ∫ t in (1-c)..99/100, 1-t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith only [hc] : 1-c ≤ 99/100)] at ht
    exact (min_eq_left (show shade t ≤ c from (min_le_right _ _).trans (by linarith only [ht.1]))).trans
      (min_eq_right (by linarith only [ht.1,hu]))
  have v := continuousDensity c
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (v.intervalIntegrable (1/100) c) (v.intervalIntegrable _ _),l,
      ← intervalIntegral.integral_add_adjacent_intervals
      (v.intervalIntegrable c (1-c)) (v.intervalIntegrable _ _),m,u,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const,integral_id,integral_id,
      smul_eq_mul,smul_eq_mul]
  unfold mass
  ring

theorem select {K : ℝ} (hc : 1/100 ≤ c) (hu : c ≤ 1/2)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (1/100) (99/100))
    (hb : (∫ t in (1/100:ℝ)..99/100, density c t * f t) ≤ mass c * K) :
    ∃ t ∈ Icc (1/100:ℝ) (99/100), f t ≤ K := by
  have iv := hf.continuousOn_mul (continuousDensity c).continuousOn
  have iw := ((continuousDensity c).intervalIntegrable (1/100) (99/100) (μ:=volume)).mul_const K
  obtain ⟨t,ht,he⟩ := exists_le_intervalIntegral_average (by norm_num : (1/100:ℝ) < 99/100) (iv.sub iw)
  rw [intervalIntegral.integral_sub iv iw,intervalIntegral.integral_mul_const, integrate hc hu] at he
  have ht' : 0 < density c t :=
    lt_min (lt_min (lt_of_lt_of_le (by norm_num) ht.1) (by linarith only [ht.2]))
      (lt_of_lt_of_le (by norm_num) hc)
  exact ⟨t,ht,(mul_le_mul_iff_right₀ ht').mp (sub_nonpos.mp (he.trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) (by norm_num))))⟩

variable {d : ℕ} {X : CMatrix d}

theorem pay (p : CMatrix d →ₗ[ℝ] ℝ) (hp : ∀ Y, 0 ≤ Y → 0 ≤ p Y)
    (hx : 0 ≤ X) (hc : 1/100 ≤ c) :
    (∫ s in (1/100:ℝ)..99/100, density c s * p (matrixSpectralCut X s)) ≤ c*p X := by
  obtain ⟨i,h⟩ := segment p hp hx
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by linarith only [hc]))
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num) (i.continuousOn_mul (continuousDensity c).continuousOn)
    (i.const_mul _)
  intro t _
  exact mul_le_mul_of_nonneg_right (min_le_right _ _)
    (hp _ (matrixSpectralCut_isStarProjection hx.isSelfAdjoint.isHermitian t).nonneg)

end MIPStar.Connes.Phase3Obstruction.Cape
