module

public import Connes.SmoothCover.Separation

/-!
# Trimming one smoothed projection

Retain the part of Q on which the original lower cut R has compression at
least 1−c. Its rank is bounded by rank R, including when R is zero. The
discarded normalized mass is charged to the squared angle previously
estimated in Separation.
-/

@[expose] public section
namespace MIPStar.Connes.SmoothCover

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d : ℕ} {Q R P A p : CMatrix d} {c : ℝ}

noncomputable def trim (Q R : CMatrix d) (c : ℝ) :=
  matrixSpectralCut (Q * R * Q) (1 - c)

theorem trim_proj (hQ : IsStarProjection Q) (hR : IsStarProjection R) (c : ℝ) :
    IsStarProjection (trim Q R c) :=
  matrixSpectralCut_isStarProjection
    (matrixProjection_compression_bounds hQ hR).1.isSelfAdjoint.isHermitian _

theorem trim_le (hQ : IsStarProjection Q) (hR : IsStarProjection R) (hc : c < 1) :
    trim Q R c ≤ Q := by
  refine (cut_support _ (sub_pos.mpr hc)).trans ?_
  apply matrixRealSupport_le_projection
    (matrixProjection_compression_bounds hQ hR).1.isSelfAdjoint.isHermitian hQ
  rw [mul_assoc (Q * R), hQ.isIdempotentElem.eq]

theorem trim_rank (hQ : IsStarProjection Q) (hR : IsStarProjection R) (hc : c < 1) :
    (trim Q R c).rank ≤ R.rank := by
  exact (matrixSpectralCut_rank_le
    (matrixProjection_compression_bounds hQ hR).1.isSelfAdjoint.isHermitian
    (sub_pos.mpr hc)).trans
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

private theorem cut_scale (hA : 0 ≤ A) {s : ℝ} (hs : 0 < s) :
    s • matrixSpectralCut A s ≤ A := by
  have he := smul_le_smul_of_nonneg_left (matrixSpectralCut_le_scaled hA hs) hs.le
  rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul] at he
  exact he

/-- This is an operator estimate on every subprojection of the retained cut. -/
theorem trim_angle (hQ : IsStarProjection Q) (hR : IsStarProjection R) (hc : c < 1)
    (hp : IsStarProjection p) (hle : p ≤ trim Q R c) : p * (1 - R) * p ≤ c • p := by
  have ht := trim_proj hQ hR c
  have hq := hle.trans (trim_le hQ hR hc)
  have he : (1 - c) • trim Q R c ≤ Q * R * Q :=
    cut_scale (matrixProjection_compression_bounds hQ hR).1 (sub_pos.mpr hc)
  have hb := star_left_conjugate_le_conjugate he p
  rw [hp.isSelfAdjoint.star_eq, mul_smul_comm, smul_mul_assoc,
    (IsStarProjection.le_iff_mul_eq_left hp ht).mp hle, hp.isIdempotentElem.eq,
    ← mul_assoc p, ← mul_assoc p, (IsStarProjection.le_iff_mul_eq_left hp hQ).mp hq,
    mul_assoc (p * R), (IsStarProjection.le_iff_mul_eq_right hp hQ).mp hq,
    sub_smul, one_smul] at hb
  rw [mul_sub, mul_one, sub_mul, hp.isIdempotentElem.eq]
  exact sub_le_comm.mp hb

private theorem low_trace (hA1 : A ≤ 1) (hP : IsStarProjection P)
    (hPQ : Q * P = P) (hQA : Q * A = A) (hQ : IsStarProjection Q)
    (hlo : (1 - P) * A ≤ (1 - c) • (1 - P)) :
    c * (normalizedTrace (Q - P)).re ≤ (normalizedTrace (Q - A)).re := by
  have he := normalizedTrace_mul_re_mono hQ.nonneg hlo
  rw [← mul_assoc, mul_smul_comm, mul_sub, mul_one, hPQ, sub_mul, hQA,
    normalizedTrace_real_smul, normalizedTrace_sub, normalizedTrace_sub,
    Complex.sub_re, Complex.sub_re] at he
  have hh := normalizedTrace_mul_re_mono hP.nonneg hA1
  rw [mul_one] at hh
  rw [normalizedTrace_sub, normalizedTrace_sub, Complex.sub_re, Complex.sub_re]
  linarith only [he, hh]

/-- Only the directions making a large angle with R are lost. -/
theorem trim_loss (hQ : IsStarProjection Q) (hR : IsStarProjection R) (hc : c < 1) :
    c * (normalizedTrace (Q - trim Q R c)).re ≤ hsNorm ((1 - R) * Q) ^ 2 := by
  have ⟨ha,hb⟩ := matrixProjection_compression_bounds hQ hR
  have hp := trim_proj hQ hR c
  have he := low_trace hb hp ((IsStarProjection.le_iff_mul_eq_right hp hQ).mp (trim_le hQ hR hc))
    (by rw [← mul_assoc, ← mul_assoc, hQ.isIdempotentElem.eq]) hQ (cut_outside ha (1-c))
  rw [← projection_product_trace hR.one_sub hQ, mul_sub, mul_one]
  rw [normalizedTrace_sub Q (Q * R * Q), normalizedTrace_mul_comm (Q * R) Q, ← mul_assoc,
      hQ.isIdempotentElem.eq, ← normalizedTrace_sub] at he
  exact he

end MIPStar.Connes.SmoothCover
