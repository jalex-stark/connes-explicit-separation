module

public import Connes.BroadClip.Cubic

@[expose] public section
/-!
# Weighted coarea with the curved threshold

Use the exact spectral-step integrals of Gao–Yu–Zhi from ThomGame.Analysis.
The averaging parameter is the transformed threshold. Pairwise
Cauchy–Schwarz couples its slope to the energy weights.
-/
namespace MIPStar.Connes.BroadClip
open ThomGame.Analysis MeasureTheory Set
open SlopeCut (weight positive)
noncomputable section
variable {a b m x y c : ℝ} {ι : Type*} [Fintype ι]

theorem edge (hx : 0 ≤ x) (hu : x ≤ 1) (hy : 0 ≤ y) (hv : y ≤ 1)
    (hab : curve a ≤ b) (hc : 0 ≤ c) :
    c * (∫ s in curve a..b, (spectralStep s (curve y) - spectralStep s (curve x))^2) ≤
      Real.sqrt (9/2 * (c * weight x y)) * Real.sqrt (c * (y-x)^2) := by
  refine (mul_le_mul_of_nonneg_left
    (spectralStep_sq_sub_intervalIntegral_le _ _ _ _ hab) hc).trans ?_
  rw [← Real.sqrt_mul (mul_nonneg (by norm_num) (mul_nonneg hc (positive hx hu hy hv)))]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left (cost hx hu hy hv) (sq_nonneg c)]

theorem coarea (hab : curve a ≤ b) (c x y : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (hy : ∀ i, y i ∈ Icc (0:ℝ) 1) :
    (∫ s in curve a..b, ∑ i, c i * (spectralStep s (curve (y i)) -
      spectralStep s (curve (x i)))^2) ≤
      Real.sqrt (9/2 * (∑ i, c i * weight (x i) (y i)) * ∑ i, c i * (y i-x i)^2) := by
  have hp (i : ι) : 0 ≤ 9/2 * (c i * weight (x i) (y i)) :=
    mul_nonneg (by norm_num) (mul_nonneg (hc i) (positive (hx i).1 (hx i).2 (hy i).1 (hy i).2))
  have hq (i : ι) : 0 ≤ c i * (y i-x i)^2 := mul_nonneg (hc i) (sq_nonneg _)
  rw [intervalIntegral.integral_finset_sum]
  · simp only [intervalIntegral.integral_const_mul]
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      edge (hx i).1 (hx i).2 (hy i).1 (hy i).2 hab (hc i))).trans ?_
    have h := Real.sum_sqrt_mul_sqrt_le Finset.univ hp hq
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => hp i),← Finset.mul_sum] at h
    exact h
  intro i _
  exact ((spectralStep_sq_sub_integrable _ _).const_mul (c i)).intervalIntegrable

end
end MIPStar.Connes.BroadClip
