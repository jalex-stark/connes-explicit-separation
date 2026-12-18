module

public import Connes.Cover.Operator

/-!
# A resolvent bound with one inverse power of the spectral level

Write O for the projection where A > t, and D for a resolvent update.
The elementary bound D ≤ λ (λ I + A)⁻¹ gives O D O ≤ (λ/t) I.
Transferring this estimate to a spectral projection S of D at level s
yields S O S ≤ (λ/(s t)) S. The gain over a bound through A² is one
power of t. The matrices A and the update projection need not commute.
-/

@[expose] public section
namespace MIPStar.Connes.Resolve

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d : ℕ} {A F S : CMatrix d} {lam t s : ℝ}

theorem outside_resolvent (ha : 0 ≤ A) (hl : 0 < lam) (ht : 0 < t) :
    (1 - matrixClosedLowSpectralCut A t) * matrixPositiveResolvent lam A *
      (1 - matrixClosedLowSpectralCut A t) ≤ t⁻¹ • (1 : CMatrix d) := by
  have ho : 1 - matrixClosedLowSpectralCut A t =
      cfc (fun x : ℝ => 1 - if 0 ≤ x ∧ x ≤ t then 1 else 0) A := by
    rw [cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),cfc_const_one ℝ A ha.isSelfAdjoint]
    rfl
  have hu : cfc (fun _ : ℝ => t⁻¹) A = t⁻¹ • (1 : CMatrix d) := by
    rw [cfc_const _ _ ha.isSelfAdjoint,Algebra.algebraMap_eq_smul_one]
  rw [ho,matrixPositiveResolvent,←hu,
    ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
    ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  apply cfc_mono _ (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)
  intro x hx
  have h := spectrum_nonneg_of_nonneg ha hx
  by_cases he : x ≤ t
  · simp only [h,he,and_self,ite_true,sub_self,zero_mul]
    exact inv_nonneg.mpr ht.le
  simp only [he,and_false,ite_false,sub_zero,one_mul,mul_one]
  simpa only [one_div] using one_div_le_one_div_of_le ht (show t ≤ lam+x by linarith only [hl,not_le.mp he])

theorem update_le_inverse (ha : 0 ≤ A) (hf : 0 ≤ F) (hl : 0 < lam) :
    matrixProjectionResolventDifference lam A F ≤ lam • matrixPositiveResolvent lam A :=
  smul_le_smul_of_nonneg_left
    (sub_le_self _ (matrixPositiveResolvent_nonneg hl (add_nonneg ha hf))) hl.le

theorem leakage (ha : 0 ≤ A) (hf : IsStarProjection F) (hl : 0 < lam)
    (ht : 0 < t) (hs : 0 < s)
    (he : S = matrixSpectralCut (matrixProjectionResolventDifference lam A F) s) :
    S * (1 - matrixClosedLowSpectralCut A t) * S ≤
      (s⁻¹ * lam * t⁻¹) • S := by
  let O := 1 - matrixClosedLowSpectralCut A t
  have ho : IsStarProjection O := (matrixClosedLowSpectralCut_isStarProjection _ _).one_sub
  have hd := matrixProjectionResolventDifference_nonneg hl ha hf
  have hS : IsStarProjection S := he.symm ▸ matrixSpectralCut_isStarProjection
    hd.isSelfAdjoint.isHermitian s
  have h₁ : S ≤ (s⁻¹ * lam) • matrixPositiveResolvent lam A := by
    rw [he,mul_smul]
    exact (matrixSpectralCut_le_scaled hd hs).trans
      (smul_le_smul_of_nonneg_left (update_le_inverse ha hf.nonneg hl) (inv_nonneg.mpr hs.le))
  have h₂ := star_left_conjugate_le_conjugate h₁ O
  rw [ho.isSelfAdjoint.star_eq,mul_smul_comm,smul_mul_assoc] at h₂
  have h₃ := h₂.trans (smul_le_smul_of_nonneg_left (outside_resolvent ha hl ht)
    (mul_nonneg (inv_nonneg.mpr hs.le) hl.le))
  rw [smul_smul] at h₃
  have h₄ := Cover.adjoint_sandwich_bound (O*S)
    (show 0 ≤ s⁻¹ * lam * t⁻¹ by positivity) (by
      rw [StarMul.star_mul,hS.isSelfAdjoint.star_eq,ho.isSelfAdjoint.star_eq,←mul_assoc,
        mul_assoc O,hS.isIdempotentElem.eq]
      exact h₃)
  apply Cover.compress_bound hS hS le_rfl
  rw [StarMul.star_mul,hS.isSelfAdjoint.star_eq,ho.isSelfAdjoint.star_eq,←mul_assoc,
    mul_assoc S O O,ho.isIdempotentElem.eq] at h₄
  exact h₄

end MIPStar.Connes.Resolve
