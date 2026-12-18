module

public import Connes.SmoothCover.Test

/-!
# Differential control of the increment test

For the affine resolvent R = (λ+S+tF)⁻¹ we have −R′=RFR=(RF)(RF)*.
Test this positive derivative directly. The term with [U,R]F is the
column energy controlled by the GYZ integrated potential estimate.
-/

@[expose] public section
namespace MIPStar.Connes.SmoothCover

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : ℕ} {lam t : ℝ} {S F U E : CMatrix d}

theorem test_deriv {A : ℝ → CMatrix d} {B : CMatrix d} (h : HasDerivAt A B t) (U E : CMatrix d) :
    HasDerivAt (fun s => test U E (A s)) (test U E B) t :=
  (normalizedTrace_re_hasDerivAt (((h.const_mul U).sub (h.mul_const U)).const_mul
      (star E))).sub
    ((normalizedTrace_re_hasDerivAt (h.const_mul (star E * E))).const_mul (1/2))

theorem test_resolvent_deriv (hl : 0 < lam) (hs : 0 ≤ S) (hf : IsStarProjection F)
    (ht : 0 ≤ t) (U E : CMatrix d) :
    HasDerivAt (fun s => -test U E (matrixAffineResolvent lam S F s))
      (test U E (matrixAffineResolvent lam S F t * F * matrixAffineResolvent lam S F t)) t := by
  have h := (test_deriv (matrixAffineResolvent_hasDerivAt hl hs hf.nonneg ht) U E).neg
  simpa only [neg_mul, test_neg, neg_neg] using! h

private theorem rf_bound (hl : 0 < lam) (hs : 0 ≤ S) (hf : IsStarProjection F)
    (ht : 0 ≤ t) (U : CMatrix d) :
    hsNorm (U * (matrixAffineResolvent lam S F t * F) -
      matrixAffineResolvent lam S F t * F * U) ^ 2 ≤
    2 * matrixResolventColumnEnergy lam S F U t +
      2 * lam⁻¹^2 * hsNorm (U*F-F*U)^2 := by
  let R := matrixAffineResolvent lam S F t
  have r : matrixOpNorm R ≤ lam⁻¹ := by
    rw [show R = matrixPositiveResolvent lam (S + t • F) from
      matrixAffineResolvent_eq_positive hl hs hf.nonneg ht]
    exact matrixPositiveResolvent_norm_le hl (add_nonneg hs (smul_nonneg ht hf.nonneg))
  have a := pow_le_pow_left₀ (hsNorm_nonneg _)
    ((hsNorm_mul_le_left R (U*F-F*U)).trans
      (mul_le_mul_of_nonneg_right r (hsNorm_nonneg _))) 2
  change hsNorm (U*(R*F)-R*F*U)^2 ≤ 2 * hsNorm ((U*R-R*U)*F)^2 + _
  rw [show U*(R*F)-R*F*U = (U*R-R*U)*F + R*(U*F-F*U) by noncomm_ring]
  apply (hsNorm_add_sq_le_two _ _).trans
  linarith only [a]

theorem test_deriv_bound [NeZero d] (hl : 0 < lam) (hs : 0 ≤ S) (hf : IsStarProjection F)
    (ht : 0 ≤ t) (hu : IsSelfAdjoint U) (he : star E = -E) :
    test U E (matrixAffineResolvent lam S F t * F * matrixAffineResolvent lam S F t) ≤
      4 * matrixResolventColumnEnergy lam S F U t +
        4 * lam⁻¹^2 * hsNorm (U*F-F*U)^2 := by
  let R := matrixAffineResolvent lam S F t
  have hr : IsSelfAdjoint R := by
    rw [show R = matrixPositiveResolvent lam (S + t • F) from
      matrixAffineResolvent_eq_positive hl hs hf.nonneg ht]
    exact matrixPositiveResolvent_isSelfAdjoint _ _
  have h := test_upper hu he (R*F)
  rw [star_mul, hr.star_eq, hf.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc R F F,
    hf.isIdempotentElem.eq] at h
  exact h.trans (by
    have a := rf_bound hl hs hf ht U
    unfold R
    linarith only [a])

end MIPStar.Connes.SmoothCover
