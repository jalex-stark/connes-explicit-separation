module

public import scratch.connes.AltPort.MatrixLowSpectralComplement
public import scratch.connes.AltPort.MatrixResolventSpectralRounding
public import scratch.connes.AltPort.ProjectionOrder
public import scratch.connes.AltPort.MatrixCPCompat

/-!
# Local resolvent and spectral leakage in operator order

For a positive state S and projection F, sandwich the inverse update D between
copies of S. The contraction SR and F ≤ 1 give SDS ≤ λ I. A spectral cut Q of
D at s ≥ γ then gives Q S² Q ≤ (λ/γ) I, without any dependence on rank.
-/
@[expose] public section
namespace MIPStar.Connes.Cover

open MIPStar.Connes.AltPort
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d : ℕ} {S F Q p A : CMatrix d} {lam γ s t δ : ℝ}

/-- FINITE2 (13), at a single step of the resolvent update. -/
theorem resolvent_sandwich (hlam : 0 < lam) (hS : 0 ≤ S) (hF : IsStarProjection F) :
    S * matrixProjectionResolventDifference lam S F * S ≤ lam • (1 : CMatrix d) := by
  have hd := star_left_conjugate_le_conjugate
    (matrixProjectionResolventDifference_le_gram hlam hS hF) S
  rw [hS.isSelfAdjoint.star_eq, mul_smul_comm, smul_mul_assoc] at hd
  refine hd.trans (smul_le_smul_of_nonneg_left ?_ hlam.le)
  have hp := matrixPositiveResolvent_self_mul_nonneg hlam hS
  have hc := star_right_conjugate_le_conjugate hF.le_one (S * matrixPositiveResolvent lam S)
  have hh := matrix_positive_contraction_mul_self_le_one hp
    (matrixPositiveResolvent_self_mul_le_one hlam hS)
  rw [mul_one, hp.isSelfAdjoint.star_eq] at hc
  have hcomm := (matrixPositiveResolvent_self_mul_commute hlam hS).eq
  rw [← mul_assoc S, ← mul_assoc S, mul_assoc _ (matrixPositiveResolvent lam S) S, ← hcomm]
  exact hc.trans hh

/-- Both Gram matrices have the same operator norm. -/
theorem adjoint_sandwich_bound (X : CMatrix d) (hδ : 0 ≤ δ)
    (hX : X * star X ≤ δ • (1 : CMatrix d)) : star X * X ≤ δ • (1 : CMatrix d) := by
  have h₁ := CStarAlgebra.norm_le_iff_le_algebraMap _ hδ (mul_star_self_nonneg X)
  have h₂ := CStarAlgebra.norm_le_iff_le_algebraMap _ hδ (star_mul_self_nonneg X)
  rw [Algebra.algebraMap_eq_smul_one] at h₁ h₂
  apply h₂.mp
  rw [CStarRing.norm_star_mul_self, ← CStarRing.norm_self_mul_star]
  exact h₁.mpr hX

/-- A cut at or above γ admits a uniform scalar majorant. -/
theorem spectral_cut_le (hA : 0 ≤ A) (hγ : 0 < γ) (hs : γ ≤ s) :
    matrixSpectralCut A s ≤ γ⁻¹ • A := by
  exact (matrixSpectralCut_le_scaled hA (hγ.trans_le hs)).trans
    (smul_le_smul_of_nonneg_right (by
      simpa only [one_div] using one_div_le_one_div_of_le hγ hs) hA)

/-- Transfer the previous state from outside the update to inside its cut. -/
theorem cut_sandwich (hS : 0 ≤ S) (hA : 0 ≤ A) (hγ : 0 < γ) (hs : γ ≤ s)
    (hlam : 0 < lam) (hD : S * A * S ≤ lam • (1 : CMatrix d)) :
    matrixSpectralCut A s * S ^ 2 * matrixSpectralCut A s ≤
      (γ⁻¹ * lam) • (1 : CMatrix d) := by
  have hQ := matrixSpectralCut_isStarProjection hA.isSelfAdjoint.isHermitian s
  have hcut := star_left_conjugate_le_conjugate (spectral_cut_le hA hγ hs) S
  rw [hS.isSelfAdjoint.star_eq, mul_smul_comm, smul_mul_assoc] at hcut
  have hb := hcut.trans (smul_le_smul_of_nonneg_left hD (inv_nonneg.mpr hγ.le))
  rw [smul_smul] at hb
  have hX := adjoint_sandwich_bound (S * matrixSpectralCut A s)
    (mul_nonneg (inv_nonneg.mpr hγ.le) hlam.le) (by
      rw [StarMul.star_mul, hQ.isSelfAdjoint.star_eq, hS.isSelfAdjoint.star_eq,
        ← mul_assoc, mul_assoc S _ _, hQ.isIdempotentElem.eq]
      exact hb)
  simpa only [StarMul.star_mul, hQ.isSelfAdjoint.star_eq, hS.isSelfAdjoint.star_eq,
    sq, mul_assoc] using hX

/-- An absolute operator bound on Q compresses to a relative bound on p ≤ Q. -/
theorem compress_bound (hQ : IsStarProjection Q) (hp : IsStarProjection p) (hle : p ≤ Q)
    (h : Q * A * Q ≤ δ • (1 : CMatrix d)) : p * A * p ≤ δ • p := by
  have hb := star_left_conjugate_le_conjugate h p
  rw [hp.isSelfAdjoint.star_eq, mul_smul_comm, mul_one, smul_mul_assoc, hp.isIdempotentElem.eq,
    ← mul_assoc p, ← mul_assoc p, (projection_le_iff_mul_eq_left hp hQ).mp hle,
    mul_assoc (p * A), (projection_le_iff_mul_eq_right hp hQ).mp hle] at hb
  exact hb

/-- The complement of the low spectral cut costs at most (λ/γ)t⁻² in operator order. -/
theorem low_cut_leakage (hS : 0 ≤ S) (hF : IsStarProjection F) (hγ : 0 < γ) (hs : γ ≤ s)
    (hlam : 0 < lam) (ht : 0 < t)
    (hQ : Q = matrixSpectralCut (matrixProjectionResolventDifference lam S F) s)
    (hp : IsStarProjection p) (hle : p ≤ Q) :
    p * (1 - matrixClosedLowSpectralCut S t) * p ≤ ((t⁻¹)^2 * (γ⁻¹ * lam)) • p := by
  subst Q
  have hA := matrixProjectionResolventDifference_nonneg hlam hS hF
  have hproj := matrixSpectralCut_isStarProjection hA.isSelfAdjoint.isHermitian s
  have hc := star_left_conjugate_le_conjugate
    (matrixClosedLowSpectralCut_complement_le_square hS ht)
    (matrixSpectralCut (matrixProjectionResolventDifference lam S F) s)
  rw [hproj.isSelfAdjoint.star_eq, mul_smul_comm, smul_mul_assoc] at hc
  have hh := cut_sandwich hS hA hγ hs hlam (resolvent_sandwich hlam hS hF)
  refine compress_bound hproj hp hle (hc.trans ?_)
  rw [← smul_smul]
  exact smul_le_smul_of_nonneg_left hh (sq_nonneg _)

end MIPStar.Connes.Cover
