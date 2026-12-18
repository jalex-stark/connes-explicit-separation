module

public import Connes.SmoothCover.Derivative

/-!
# An inverse-first-power estimate for resolvent increments

The scalar integration uses the interval calculus pattern of GYZ,
MatrixResolventIntegratedBound at the revision documented in ThomGame.Analysis.
Here the functional depends on the full increment itself. No endpoint
bound on the column commutator is used.
-/

@[expose] public section
namespace MIPStar.Connes.SmoothCover

open ThomGame.Analysis MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : ℕ} [NeZero d] {lam : ℝ} {S F U E : CMatrix d}

theorem integrate_test (hl : 0 < lam) (hs : 0 ≤ S) (hf : IsStarProjection F)
    (hu : IsSelfAdjoint U) (he : star E = -E) :
    test U E (matrixProjectionResolventDifference lam S F) ≤
      lam * (4 * (∫ t in (0 : ℝ)..1, matrixResolventColumnEnergy lam S F U t) +
        4 * lam⁻¹^2 * hsNorm (U*F-F*U)^2) := by
  let R := matrixAffineResolvent lam S F
  let G : ℝ → ℝ := fun t => -test U E (R t)
  let Z := matrixResolventColumnEnergy lam S F U
  let c := 4 * lam⁻¹^2 * hsNorm (U*F-F*U)^2
  have hZ : ContinuousOn Z (Set.Icc 0 1) :=
    (matrixResolventColumnEnergy_continuousOn hl hs hf.nonneg U).mono fun _ ht => ht.1
  have hG : ContinuousOn G (Set.Icc 0 1) := fun t ht =>
    (test_resolvent_deriv hl hs hf ht.1 U E).continuousAt.continuousWithinAt
  have hdiff (t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
      HasDerivWithinAt G (test U E (R t * F * R t)) (Set.Ioi t) t :=
    (test_resolvent_deriv hl hs hf ht.1.le U E).hasDerivWithinAt
  have hphi : ContinuousOn (fun t => 4 * Z t + c) (Set.Icc 0 1) :=
    (continuousOn_const.mul hZ).add continuousOn_const
  have m := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hG hdiff hphi.integrableOn_Icc (fun t ht => test_deriv_bound hl hs hf ht.1.le hu he)
  rw [intervalIntegral.integral_add ((hZ.intervalIntegrable_of_Icc (by norm_num)).const_mul 4)
    intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, one_smul] at m
  have r0 : R 0 = matrixPositiveResolvent lam S := by
    rw [show R 0 = _ from matrixAffineResolvent_eq_positive hl hs hf.nonneg (le_refl 0),
      zero_smul, add_zero]
  have r1 : R 1 = matrixPositiveResolvent lam (S+F) := by
    rw [show R 1 = _ from matrixAffineResolvent_eq_positive hl hs hf.nonneg zero_le_one, one_smul]
  have eq : test U E (matrixProjectionResolventDifference lam S F) = lam * (G 1 - G 0) := by
    rw [matrixProjectionResolventDifference, test_smul, test_sub]
    unfold G
    rw [r0,r1]
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left m hl.le

theorem step_bound (hl : 0 < lam) (hs : 0 ≤ S) (hf : IsStarProjection F)
    (hu : IsSelfAdjoint U) :
    hsNorm (U * matrixProjectionResolventDifference lam S F -
      matrixProjectionResolventDifference lam S F * U) ^ 2 ≤
      8 * lam * (∫ t in (0 : ℝ)..1, matrixResolventColumnEnergy lam S F U t) +
        (8 / lam) * hsNorm (U*F-F*U)^2 := by
  have hd := matrixProjectionResolventDifference_nonneg hl hs hf
  have h := (test_lower U (matrixProjectionResolventDifference_le_one hl hs hf)).trans
    (integrate_test hl hs hf hu (matrix_commutator_star hu hd.isSelfAdjoint))
  have k : lam * (4 * lam⁻¹^2 * hsNorm (U*F-F*U)^2) =
      (4/lam) * hsNorm (U*F-F*U)^2 := by field_simp
  rw [mul_add, k, div_eq_mul_inv (4:ℝ) lam] at h
  rw [div_eq_mul_inv (8:ℝ) lam]
  linarith only [h]

theorem symmetry_bound (hl : 0 < lam) (F : ℕ → CMatrix d) (hf : ∀ i, IsStarProjection (F i))
    (hu : IsSelfAdjoint U) (huu : U * U = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, hsNorm (U * matrixResolventDifferenceFamily lam 0 F i -
      matrixResolventDifferenceFamily lam 0 F i * U)^2) ≤
      (40 / lam) * ∑ i ∈ Finset.range n, hsNorm (U*F i-F i*U)^2 := by
  have h := matrixResolvent_integrated_family hl F hf U hu huu n
  have p := Finset.sum_le_sum (s := Finset.range n) (fun i _ =>
    step_bound hl (matrixProjectionPartialSum_nonneg (le_refl 0) F hf i) (hf i) hu)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at p
  apply p.trans
  apply (add_le_add_left (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 8*lam)) _).trans
  apply le_of_eq
  rw [← mul_assoc, ← add_mul]
  congr 1
  field_simp
  ring

end MIPStar.Connes.SmoothCover
