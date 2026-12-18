module

public import scratch.connes.Refine.Cap

/-! Convert a weighted missing-mass estimate to an upper bound on the
positive trace defect. The support projection in Cauchy–Schwarz removes
the dependence on the number of summands. -/

@[expose] public section
namespace MIPStar.Connes.Refine

open AltPort
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d : ℕ} {X S Q Z D F : CMatrix d} {s : ℝ}

theorem one_sided (hX : 0 ≤ X) (hX1 : X ≤ 1) (hQ : IsStarProjection Q) :
    X - Q ≤ X * (1 - Q) + (1 - Q) * X := by
  have hb := star_left_conjugate_le_conjugate hX1 Q
  rw [hQ.isSelfAdjoint.star_eq, mul_one, hQ.isIdempotentElem.eq] at hb
  have hc := star_left_conjugate_le_conjugate hX (1 - Q)
  rw [hQ.one_sub.isSelfAdjoint.star_eq, mul_zero, zero_mul] at hc
  apply sub_nonneg.mp
  rw [show X * (1 - Q) + (1 - Q) * X - (X - Q) =
      (1 - Q) * X * (1 - Q) + (Q - Q * X * Q) by
    simp only [mul_sub, sub_mul, mul_one, one_mul]
    abel]
  exact add_nonneg hc (sub_nonneg.mpr hb)

private theorem pair_flip (hX : 0 ≤ X) (hQ : IsStarProjection Q) (hZ : IsStarProjection Z) :
    (normalizedTrace ((1 - Q) * X * Z)).re = (normalizedTrace (X * (1 - Q) * Z)).re := by
  have he := congrArg Complex.re (normalizedTrace_star ((1 - Q) * X * Z))
  rw [StarMul.star_mul, StarMul.star_mul, hZ.isSelfAdjoint.star_eq, hX.isSelfAdjoint.star_eq,
    hQ.one_sub.isSelfAdjoint.star_eq, normalizedTrace_mul_comm Z] at he
  exact he.symm

variable [NeZero d]

theorem one_sided_trace (hX : 0 ≤ X) (hX1 : X ≤ 1) (hQ : IsStarProjection Q)
    (hS : IsStarProjection S) (hSX : S * X = X) :
    (normalizedTrace (X - Q)⁺).re ≤ 2 * Real.sqrt (normalizedTrace S).re * hsNorm ((1 - Q) * X) := by
  obtain ⟨Z,hZ,hz,_⟩ := normalizedTrace_posPart_variational
    (hX.isSelfAdjoint.sub hQ.isSelfAdjoint).isHermitian
  have hi := normalizedTrace_mul_re_mono hZ.nonneg (one_sided hX hX1 hQ)
  rw [normalizedTrace_mul_comm Z, hz, normalizedTrace_mul_comm Z, add_mul,
    normalizedTrace_add, Complex.add_re, pair_flip hX hQ hZ] at hi
  have hs := normalizedTrace_mul_re_mono hS.nonneg hZ.le_one
  rw [SmoothCover.projection_product_trace hZ hS, mul_one] at hs
  have hm := Real.le_sqrt_of_sq_le hs
  have he := ((le_abs_self _).trans
    (abs_normalizedTrace_pairing_re_le ((1 - Q) * X) (Z * S))).trans
    (mul_le_mul_of_nonneg_left hm (hsNorm_nonneg _))
  rw [StarMul.star_mul, hX.isSelfAdjoint.star_eq, hQ.one_sub.isSelfAdjoint.star_eq,
    ← mul_assoc, normalizedTrace_mul_comm _ S, ← mul_assoc, ← mul_assoc, hSX] at he
  linarith only [hi,he]

theorem capped_trace (hD : 0 ≤ D) (hD1 : D ≤ 1) (hs : 0 ≤ s)
    (hF : IsStarProjection F) (hr : D.rank ≤ F.rank) (hQ : IsStarProjection Q) :
    (normalizedTrace (D - Q)⁺).re ≤ s * (normalizedTrace F).re +
      2 * Real.sqrt (normalizedTrace F).re * hsNorm ((1 - Q) * cap D s) := by
  have hX := cap_pos D s
  have ht := normalizedTrace_posPart_add_le (hD.isSelfAdjoint.sub hX.isSelfAdjoint)
    (hX.isSelfAdjoint.sub hQ.isSelfAdjoint)
  rw [sub_add_sub_cancel, (CFC.posPart_eq_self _).mpr (sub_nonneg.mpr (cap_le hD hs))] at ht
  refine ht.trans (add_le_add (cap_trace hD hs hF hr) ?_)
  by_cases hp : 0 < s
  · have hS := matrixSpectralCut_isStarProjection hD.isSelfAdjoint.isHermitian s
    have hb := matrixProjection_rank_trace_mono hS hF
      ((matrixSpectralCut_rank_le hD.isSelfAdjoint.isHermitian hp).trans hr)
    refine (one_sided_trace hX ((cap_le hD hs).trans hD1) hQ hS (cut_cap D s)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (by norm_num)) (hsNorm_nonneg _)
  have hX' : cap D s = D := by
    refine (cap_le hD hs).antisymm ?_
    refine le_trans (cfc_id' ℝ D hD.isSelfAdjoint).symm.le ?_
    apply cfc_mono _ (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _)
    exact fun x _ => (show x ≤ x - s by linarith only [le_of_not_gt hp]).trans (le_max_left _ _)
  have hS := matrixRealSupport_isStarProjection D
  have hR := (matrix_cfc_rank_le hD.isSelfAdjoint.isHermitian
    (fun x => if x = 0 then 0 else 1) (by norm_num)).trans hr
  have hb := matrixProjection_rank_trace_mono hS hF hR
  rw [hX']
  refine (one_sided_trace hD hD1 hQ hS (matrixRealSupport_mul hD.isSelfAdjoint.isHermitian)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (by norm_num)) (hsNorm_nonneg _)

end MIPStar.Connes.Refine
