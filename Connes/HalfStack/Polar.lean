module

public import Connes.GyzInterface

@[expose] public section
/-!
# Polar coverage from a half-identity lower target

Adapt the local Stack.Cutoff calculation at the interval [1/8,1/4].
The difference 1/2−(1/4)² still gives 7/16.
-/

namespace MIPStar.Connes.HalfStack

open ThomGame.Analysis Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

set_option exponentiation.threshold 1024
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

variable {d m h : ℕ}

private theorem step_loss {x b : ℝ} (hx : 0 ≤ x) (hb : b ≤ 1/4) :
    1 - spectralStep b x ≤ 16/7 * max (1/2 - x^2) 0 := by
  by_cases h : b ≤ x
  · rw [spectralStep, ite_eq_left h, sub_self]
    exact mul_nonneg (by norm_num) (le_max_right _ _)
  · rw [spectralStep, ite_eq_right h, sub_zero]
    have h2 : x^2 ≤ (1/4 : ℝ)^2 := pow_le_pow_left₀ hx ((le_of_not_ge h).trans hb) 2
    linarith only [h2, le_max_left (1/2 - x^2) 0]

/-- For each threshold up to one quarter, the missing trace is at most
16/7 of the actual one-sided coverage deficit. -/
theorem threshold_coverage (T : Matrix (Fin m) (Fin d) ℂ) {b : ℝ}
    (hb : 0 < b) (hu : b ≤ 1/4) :
    matrixTraceReal d (1 - (matrixThresholdPolar T b)ᴴ * matrixThresholdPolar T b) ≤
      16/7 * (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - Tᴴ * T)⁺).re := by
  let A : CMatrix d := matrixRectAbs T
  have hA : IsHermitian A := matrixRectAbs_isHermitian T
  have hid : cfc (fun t : ℝ => t) A = A := cfc_id' ℝ A hA
  have hone : cfc (fun _ : ℝ => (1 : ℝ)) A = 1 := cfc_const_one ℝ A hA
  have he : cfc (fun t : ℝ => t^2) A = Tᴴ * T := by
    rw [cfc_pow (fun t : ℝ => t) 2 A continuous_id.continuousOn, hid,
      pow_two]
    exact matrixRectAbs_mul_self T
  have hr : ((1/2:ℝ) • (1:CMatrix d) - Tᴴ*T)⁺ =
      cfc (fun t : ℝ => max (1/2 - t^2) 0) A := by
    have hc : cfc (fun t : ℝ => 1/2 - t^2) A = (1/2:ℝ) • (1:CMatrix d) - Tᴴ*T := by
      rw [cfc_sub (fun _ : ℝ => 1/2) (fun t => t^2) A continuous_const.continuousOn
        (continuous_id.pow 2).continuousOn,he]
      exact congrArg (fun Z => Z - Tᴴ*T) ((cfc_const (1/2:ℝ) A hA).trans
        (Algebra.algebraMap_eq_smul_one _))
    rw [matrix_posPart_eq_cfc,←hc]
    exact (cfc_comp' (fun t : ℝ => max t 0) (fun t => 1/2 - t^2) A
      (by fun_prop) ((continuous_const.sub (continuous_id.pow 2)).continuousOn) hA).symm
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

end MIPStar.Connes.HalfStack
