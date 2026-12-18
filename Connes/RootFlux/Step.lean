module

public import Connes.RootFlux.Balance

@[expose] public section
/-!
# Integrate the single affine derivative bound

Include the potential in the differentiated observable. The resulting
upper bound is a constant function of t, so no separate estimate of
the resolvent column integral is needed. The differentiability statements
are the ones from SmoothCover and ThomGame.Analysis.
-/
namespace MIPStar.Connes.RootFlux
open ThomGame.Analysis MeasureTheory
open SmoothCover (test test_smul test_sub test_upper test_resolvent_deriv)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d : ℕ} [NeZero d] {lam t : ℝ} {S F U E : CMatrix d}

def path (lam : ℝ) (S F U E : CMatrix d) (t : ℝ) :=
  lam * (-test U E (matrixAffineResolvent lam S F t)) +
    2 * matrixResolventPotential (lam • 1 + S + t • F) U

theorem derivative (hl : 0 < lam) (hs : 0 ≤ S) (hf : IsStarProjection F)
    (ht : 0 ≤ t) (hu : IsSelfAdjoint U) (huu : U*U=1) (he : star E = -E) :
    DifferentiableAt ℝ (path lam S F U E) t ∧
      deriv (path lam S F U E) t ≤ (2 / lam) * hsNorm (U*F-F*U)^2 := by
  have hd := ((test_resolvent_deriv hl hs hf ht U E).const_mul lam).add
    ((matrixResolventPotential_hasDerivAt_dissipation hl hs hf ht hu huu).const_mul 2)
  refine ⟨hd.differentiableAt,?_⟩
  refine hd.deriv.trans_le ?_
  let A := lam • (1:CMatrix d) + S + t • F
  let D := matrixAffineResolvent lam S F t
  have h₀ := add_nonneg hs (smul_nonneg ht hf.nonneg)
  have ha : 0 ≤ A := add_nonneg (add_nonneg (smul_nonneg hl.le zero_le_one) hs)
    (smul_nonneg ht hf.nonneg)
  have h₁ : lam • (1:CMatrix d) ≤ A := by
    unfold A
    rw [add_assoc]
    exact le_add_of_nonneg_right h₀
  have hD : D = matrixPositiveResolvent lam (S+t • F) :=
    matrixAffineResolvent_eq_positive hl hs hf.nonneg ht
  have h₂ : A*D = 1 := by
    unfold A
    rw [hD, add_assoc]
    exact matrixPositiveResolvent_shift_mul hl h₀
  have h₃ : D ≤ lam⁻¹ • (1:CMatrix d) := hD.trans_le (matrixPositiveResolvent_le_scalar hl h₀)
  have h₄ : IsSelfAdjoint D := hD.symm ▸ matrixPositiveResolvent_isSelfAdjoint _ _
  have hh := differential ha h₄ h₂ hf hu huu h₁ h₃
  have hy := test_upper hu he (D*F)
  rw [star_mul,h₄.star_eq,hf.isSelfAdjoint.star_eq,←mul_assoc,mul_assoc D F F,
    hf.isIdempotentElem.eq] at hy
  rw [div_eq_mul_inv]
  dsimp only [A,D] at hh hy
  linarith only [hh,mul_le_mul_of_nonneg_left hy hl.le]

theorem integrate (hl : 0 < lam) (hs : 0 ≤ S) (hf : IsStarProjection F)
    (hu : IsSelfAdjoint U) (huu : U*U=1) (he : star E = -E) :
    test U E (matrixProjectionResolventDifference lam S F) +
      2*matrixResolventPotential (lam • 1+(S+F)) U ≤
      (2/lam)*hsNorm (U*F-F*U)^2 + 2*matrixResolventPotential (lam • 1+S) U := by
  let G := path lam S F U E
  let B := (2/lam)*hsNorm (U*F-F*U)^2
  have hG : ContinuousOn G (Set.Icc 0 1) := fun t ht =>
    (derivative hl hs hf ht.1 hu huu he).1.continuousAt.continuousWithinAt
  have hdiff (t : ℝ) (ht : t ∈ Set.Ioo 0 1) : HasDerivWithinAt G (deriv G t) (Set.Ioi t) t :=
    (derivative hl hs hf ht.1.le hu huu he).1.hasDerivAt.hasDerivWithinAt
  have hc : ContinuousOn (fun _ : ℝ => B) (Set.Icc 0 1) := continuousOn_const
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hG hdiff hc.integrableOn_Icc (fun t ht => (derivative hl hs hf ht.1.le hu huu he).2)
  rw [intervalIntegral.integral_const,sub_zero,one_smul] at h
  unfold G path B at h
  rw [matrixAffineResolvent_eq_positive hl hs hf.nonneg (le_refl 0),
    matrixAffineResolvent_eq_positive hl hs hf.nonneg zero_le_one,
    zero_smul,add_zero,add_zero,one_smul,add_assoc] at h
  rw [matrixProjectionResolventDifference,test_smul,test_sub]
  linarith only [h]

theorem step_bound (hl : 0 < lam) (hs : 0 ≤ S) (hf : IsStarProjection F)
    (hu : IsSelfAdjoint U) (huu : U*U=1) :
    hsNorm (U * CFC.sqrt (matrixProjectionResolventDifference lam S F) -
      CFC.sqrt (matrixProjectionResolventDifference lam S F) * U)^2 +
      2*matrixResolventPotential (lam • 1+(S+F)) U ≤
      (2/lam)*hsNorm (U*F-F*U)^2 + 2*matrixResolventPotential (lam • 1+S) U := by
  obtain ⟨E,he,h⟩ := RootCover.test_root
    (matrixProjectionResolventDifference_nonneg hl hs hf) hu
  exact (add_le_add h le_rfl).trans (integrate hl hs hf hu huu he)

end
end MIPStar.Connes.RootFlux
