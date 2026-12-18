module

public import Connes.SmoothCover.Spectral

/-!
# A squared angle estimate from a one-sided spectral gap

Pair the perturbation against (1−R)Q, where Q is a high cut of the
perturbed effect and R a cut of the original effect at a lower level.
No bound on the rank or number of effects is involved.
-/

@[expose] public section
namespace MIPStar.Connes.SmoothCover

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d : ℕ} {J Q : CMatrix d}

theorem projection_product_trace (hJ : IsStarProjection J) (hQ : IsStarProjection Q) :
    (normalizedTrace (Q * J)).re = hsNorm (J * Q) ^ 2 := by
  have he := congrArg Complex.re (normalizedTrace_gram (J * Q))
  rw [Complex.ofReal_re, StarMul.star_mul, hQ.isSelfAdjoint.star_eq, hJ.isSelfAdjoint.star_eq,
      ← mul_assoc, mul_assoc Q J J, hJ.isIdempotentElem.eq,
      normalizedTrace_mul_comm, ← mul_assoc, hQ.isIdempotentElem.eq] at he
  exact he

variable [NeZero d] {D Z : CMatrix d} {r s : ℝ}

theorem projection_separation (hJ : IsStarProjection J) (hQ : IsStarProjection Q)
    (hd : J * D ≤ r • J) (hz : s • Q ≤ Z * Q) :
    (s - r) * hsNorm (J * Q) ≤ hsNorm (D - Z) := by
  have hup := normalizedTrace_mul_re_mono hQ.nonneg hd
  rw [← mul_assoc, mul_smul_comm, normalizedTrace_real_smul, projection_product_trace hJ hQ] at hup
  have hlo := normalizedTrace_mul_re_mono hJ.nonneg hz
  rw [mul_smul_comm, normalizedTrace_real_smul, normalizedTrace_mul_comm J Q,
    projection_product_trace hJ hQ, ← mul_assoc, normalizedTrace_mul_comm (J * Z),
    ← mul_assoc] at hlo
  have hcs := (le_abs_self _).trans (abs_normalizedTrace_pairing_re_le (J * Q) (Z - D))
  rw [StarMul.star_mul, hQ.isSelfAdjoint.star_eq, hJ.isSelfAdjoint.star_eq, mul_sub,
      normalizedTrace_sub, Complex.sub_re, hsNorm_sub_comm Z D] at hcs
  rcases (hsNorm_nonneg (J * Q)).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact hsNorm_nonneg _
  apply le_of_mul_le_mul_left _ h
  linarith only [hup, hlo, hcs]

theorem cut_separation (hD : 0 ≤ D) (hZ : 0 ≤ Z) (r s : ℝ) :
    (s - r) * hsNorm ((1 - matrixSpectralCut D r) * matrixSpectralCut Z s) ≤
      hsNorm (D - Z) :=
  projection_separation
    (matrixSpectralCut_isStarProjection hD.isSelfAdjoint.isHermitian r).one_sub
    (matrixSpectralCut_isStarProjection hZ.isSelfAdjoint.isHermitian s)
    (cut_outside hD r) (cut_inside hZ s)

end MIPStar.Connes.SmoothCover
