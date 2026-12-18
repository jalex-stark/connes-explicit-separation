module

public import Connes.SlopeCut.Slope

@[expose] public section
/-!
# Weighted coarea with the curved threshold

Use the exact spectral-step integrals of Gao–Yu–Zhi from ThomGame.Analysis.
The averaging parameter is the transformed threshold. Pairwise
Cauchy–Schwarz couples its slope to the energy weights.
-/
namespace MIPStar.Connes.SlopeCut
open ThomGame.Analysis MeasureTheory Set
noncomputable section
variable {a b m x y c : ℝ} {ι : Type*} [Fintype ι]

theorem edge (hx : 0 ≤ x) (hu : x ≤ 1) (hy : 0 ≤ y) (hv : y ≤ 1)
    (ha : 15/16 ≤ a) (ha' : a ≤ 1) (hab : curve a ≤ b) (hc : 0 ≤ c) :
    c * (∫ s in curve a..b, (spectralStep s (curve y) - spectralStep s (curve x))^2) ≤
      Real.sqrt (9/7 * (c * weight x y)) * Real.sqrt (c * (y-x)^2) := by
  by_cases h : 15/16 ≤ x ∨ 15/16 ≤ y
  · refine (mul_le_mul_of_nonneg_left
      (spectralStep_sq_sub_intervalIntegral_le _ _ _ _ hab) hc).trans ?_
    rw [← Real.sqrt_mul (mul_nonneg (by norm_num) (mul_nonneg hc (positive hx hu hy hv)))]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,sq_abs]
    linarith only [mul_le_mul_of_nonneg_left (active hu hv h) (sq_nonneg c)]
  have h0 : (∫ s in curve a..b, (spectralStep s (curve y) - spectralStep s (curve x))^2) = 0 := by
    rw [←intervalIntegral.integral_zero (a:=curve a) (b:=b) (μ:=volume)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    have h₁ : ¬ t ≤ curve x := fun he => h (.inl (ha.trans ((monotone ha' hu).mp (ht.1.trans he))))
    have h₂ : ¬ t ≤ curve y := fun he => h (.inr (ha.trans ((monotone ha' hv).mp (ht.1.trans he))))
    simp only [spectralStep,ite_eq_right h₁,ite_eq_right h₂,sub_zero,zero_pow (by decide : 2 ≠ 0)]
  rw [h0,mul_zero]
  positivity

theorem coarea (ha : 15/16 ≤ a) (ha' : a ≤ 1) (hab : curve a ≤ b) (c x y : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (hy : ∀ i, y i ∈ Icc (0:ℝ) 1) :
    (∫ s in curve a..b, ∑ i, c i * (spectralStep s (curve (y i)) -
      spectralStep s (curve (x i)))^2) ≤
      Real.sqrt (9/7 * (∑ i, c i * weight (x i) (y i)) * ∑ i, c i * (y i-x i)^2) := by
  have hp (i : ι) : 0 ≤ 9/7 * (c i * weight (x i) (y i)) :=
    mul_nonneg (by norm_num) (mul_nonneg (hc i) (positive (hx i).1 (hx i).2 (hy i).1 (hy i).2))
  have hq (i : ι) : 0 ≤ c i * (y i-x i)^2 := mul_nonneg (hc i) (sq_nonneg _)
  rw [intervalIntegral.integral_finset_sum]
  · simp only [intervalIntegral.integral_const_mul]
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      edge (hx i).1 (hx i).2 (hy i).1 (hy i).2 ha ha' hab (hc i))).trans ?_
    have h := Real.sum_sqrt_mul_sqrt_le Finset.univ hp hq
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => hp i),← Finset.mul_sum] at h
    exact h
  intro i _
  exact ((spectralStep_sq_sub_integrable _ _).const_mul (c i)).intervalIntegrable

end
end MIPStar.Connes.SlopeCut
