module

public import Connes.Refine.Diagonal

/-! Weight the missing part of a high cut by a positive part of D.
This allows a trace bound in terms of the rank of D alone. -/

@[expose] public section
namespace MIPStar.Connes.Refine

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {b s t w : ℝ}
variable {D X Y F Q : CMatrix d}

noncomputable def cap (D : CMatrix d) (s : ℝ) : CMatrix d :=
  cfc (fun x : ℝ => max (x-s) 0) D

theorem cap_pos (D : CMatrix d) (s : ℝ) : 0 ≤ cap D s :=
  cfc_nonneg (fun _ _ => le_max_right _ _)

theorem cap_le (hD : 0 ≤ D) (hs : 0 ≤ s) : cap D s ≤ D := by
  refine le_trans ?_ (cfc_id' ℝ D hD.isSelfAdjoint).le
  apply cfc_mono _ (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _)
  exact fun x hx => max_le (sub_le_self _ hs) (spectrum_nonneg_of_nonneg hD hx)

theorem cut_cap (D : CMatrix d) (s : ℝ) : matrixSpectralCut D s * cap D s = cap D s := by
  rw [cap, matrixSpectralCut, ← cfc_mul _ _ D (D.finite_real_spectrum.continuousOn _)
    (D.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  by_cases hx : s ≤ x
  · simp [spectralStep, hx]
  · simp [spectralStep, hx, max_eq_right (sub_nonpos.mpr (le_of_not_ge hx))]

theorem cap_trace (hD : 0 ≤ D) (hs : 0 ≤ s)
    (hF : IsStarProjection F) (hr : D.rank ≤ F.rank) :
    (normalizedTrace (D - cap D s)).re ≤ s * (normalizedTrace F).re := by
  have hT := matrixRealSupport_isStarProjection D
  have hR := (matrix_cfc_rank_le hD.isSelfAdjoint.isHermitian
    (fun x => if x = 0 then 0 else 1) (by norm_num)).trans hr
  have h : D - cap D s ≤ s • matrixRealSupport D := by
    conv_lhs => lhs; rw [← cfc_id' ℝ D hD.isSelfAdjoint]
    rw [cap, matrixRealSupport,
      ← cfc_sub _ _ D (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _),
      ← cfc_const_mul _ _ D (D.finite_real_spectrum.continuousOn _)]
    apply cfc_mono _ (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _)
    intro x _
    by_cases hx : x = 0
    · subst x
      simp [hs]
    simp only [ite_eq_right hx, mul_one]
    exact sub_le_comm.mpr (le_max_left _ _)
  have ht := normalizedTrace_re_mono h
  rw [normalizedTrace_real_smul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (matrixProjection_rank_trace_mono hT hF hR) hs)

/-- The missed subspace lies where Y has a deficit of at least w. -/
theorem missed (hY : 0 ≤ Y) (hY1 : Y ≤ 1) (ht : t ≤ 1 - w) :
    w • (1 - matrixSpectralCut Y t) ≤ 1 - Y := by
  have h (x : ℝ) (hx : x ∈ spectrum ℝ Y) : w * (1 - spectralStep t x) ≤ 1 - x := by
    by_cases he : t ≤ x
    · rw [spectralStep, ite_eq_left he, sub_self, mul_zero]
      exact sub_nonneg.mpr ((CFC.le_one_iff (R := ℝ) Y hY.isSelfAdjoint).mp hY1 _ hx)
    rw [spectralStep, ite_eq_right he, sub_zero, mul_one]
    linarith only [ht, lt_of_not_ge he]
  have he := cfc_mono (a := Y) h (Y.finite_real_spectrum.continuousOn _)
    (Y.finite_real_spectrum.continuousOn _)
  rw [cfc_const_mul _ _ Y (Y.finite_real_spectrum.continuousOn _),
    cfc_sub _ _ Y (Y.finite_real_spectrum.continuousOn _) (Y.finite_real_spectrum.continuousOn _),
    cfc_sub _ _ Y (Y.finite_real_spectrum.continuousOn _) (Y.finite_real_spectrum.continuousOn _),
    cfc_const (1 : ℝ) Y hY.isSelfAdjoint, map_one, cfc_id' ℝ Y hY.isSelfAdjoint] at he
  exact he

variable (a : Channel U b)

theorem Channel.weighted_loss (hD : 0 ≤ D) (s : ℝ) :
    (normalizedTrace (cap D s * cap D s * a.symm (1 - matrixSpectralCut D s))).re ≤
      2 * a.variance D := by
  have hh := hD.isSelfAdjoint.isHermitian
  have h := diagonal_bound (A := a.symm (D * D)) (B := a.symm D)
    (Y := a.symm (1 - matrixSpectralCut D s)) hh (fun x => (max (x - s) 0)^2) fun x => by
      have he := a.symm_mono (square_majorant hh s x)
      rw [← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul, map_add, map_sub,
        map_smul, map_smul, map_smul, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul,
        a.symm_one] at he
      exact he
  rw [cfc_pow (fun x : ℝ => max (x - s) 0) 2 D (D.finite_real_spectrum.continuousOn _),
    sq, a.symm_trace] at h
  unfold cap Channel.variance
  linarith only [h]

theorem Channel.cap_loss (hD : 0 ≤ D) (s : ℝ) (ht : t ≤ 1 - w) :
    w * hsNorm ((1 - matrixSpectralCut (a.symm (matrixSpectralCut D s)) t) * cap D s)^2 ≤
      2 * a.variance D := by
  have hs := matrixSpectralCut_isStarProjection hD.isSelfAdjoint.isHermitian s
  have hy := a.symm_pos hs.nonneg
  have hq := (matrixSpectralCut_isStarProjection hy.isSelfAdjoint.isHermitian t).one_sub
  have hx := (cap_pos D s).isSelfAdjoint
  have hxx : 0 ≤ cap D s * cap D s := by rw [← sq]; exact hx.sq_nonneg
  have hi := normalizedTrace_mul_re_mono hxx (missed hy (a.symm_le_one hs.le_one) ht)
  rw [mul_smul_comm, normalizedTrace_real_smul, ← a.symm_one, ← map_sub, a.symm_one] at hi
  have he := congrArg Complex.re (normalizedTrace_gram
    ((1 - matrixSpectralCut (a.symm (matrixSpectralCut D s)) t) * cap D s))
  rw [Complex.ofReal_re, StarMul.star_mul, hx.star_eq, hq.isSelfAdjoint.star_eq, ← mul_assoc,
    mul_assoc _ _ (1 - _), hq.isIdempotentElem.eq, normalizedTrace_mul_comm _ (cap D s),
    ← mul_assoc] at he
  rw [← he]
  exact hi.trans (a.weighted_loss hD s)

end MIPStar.Connes.Refine
