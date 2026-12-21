import Connes.GyzInterface

/-! FINITE2 §4, directly selecting a threshold polar factor. We use the
rectangular coarea estimate on T itself over [3/8,3/4]. Thus the initial
projection is explicit and the lost mass is controlled by the positive
part of 1 - Tᴴ T, retaining the original normalization. -/

namespace MIPStar.Connes.Stack

open AltPort Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

set_option exponentiation.threshold 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

variable {d m h : ℕ}

private theorem step_loss {x b : ℝ} (hx : 0 ≤ x) (hb : b ≤ 3/4) :
    1 - spectralStep b x ≤ 16/7 * max (1 - x^2) 0 := by
  by_cases h : b ≤ x
  · rw [spectralStep, if_pos h, sub_self]
    exact mul_nonneg (by norm_num) (le_max_right _ _)
  · rw [spectralStep, if_neg h, sub_zero]
    have h2 : x^2 ≤ (3/4 : ℝ)^2 := pow_le_pow_left₀ hx ((le_of_not_ge h).trans hb) 2
    linarith only [h2, le_max_left (1 - x^2) 0]

/-- For each threshold up to three quarters, the missing trace is at most
16/7 of the actual one-sided coverage deficit. -/
theorem threshold_coverage (T : Matrix (Fin m) (Fin d) ℂ) {b : ℝ}
    (hb : 0 < b) (hu : b ≤ 3/4) :
    matrixTraceReal d (1 - (matrixThresholdPolar T b)ᴴ * matrixThresholdPolar T b) ≤
      16/7 * (normalizedTrace (1 - Tᴴ * T : CMatrix d)⁺).re := by
  let A : CMatrix d := matrixRectAbs T
  have hA : IsHermitian A := matrixRectAbs_isHermitian T
  have hid : cfc (fun t : ℝ => t) A = A := cfc_id' ℝ A hA
  have hone : cfc (fun _ : ℝ => (1 : ℝ)) A = 1 := cfc_const_one ℝ A hA
  have he : cfc (fun t : ℝ => t^2) A = Tᴴ * T := by
    rw [cfc_pow (fun t : ℝ => t) 2 A continuous_id.continuousOn, hid,
      pow_two]
    exact matrixRectAbs_mul_self T
  have hr : (1 - Tᴴ * T)⁺ = cfc (fun t : ℝ => max (1 - t^2) 0) A := by
    rw [← he]
    exact matrix_one_sub_posPart_cfc hA _ (continuous_id.pow 2)
  have hl : 1 - matrixUpperSpectralProjection A b =
      cfc (fun t : ℝ => 1 - spectralStep b t) A := by
    rw [cfc_sub (fun _ : ℝ => 1) (spectralStep b) A continuous_const.continuousOn
      (A.finite_real_spectrum.continuousOn _), hone]
    rfl
  rw [matrixThresholdPolar_initial T hb, matrixTraceReal, ← normalizedTrace_re, hl, hr,
    matrix_cfc_trace hA, matrix_cfc_trace hA, ← mul_div_assoc, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  exact step_loss (spectrum_nonneg_of_nonneg (matrixRectAbs_nonneg T)
    (hA.eigenvalues_mem_spectrum_real i)) hu

#print axioms threshold_coverage

end MIPStar.Connes.Stack
