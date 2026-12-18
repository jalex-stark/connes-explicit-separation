module

public import Connes.SmoothCover.Separation

/-!
# The small eigenvalues of the smoothed family

Although smoothing may increase the rank, testing against the support
of each original effect and its complement bounds the positive trace
error with the original ranks. Trace preservation is used separately
for each member of the family.
-/

@[expose] public section
namespace MIPStar.Connes.SmoothCover

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d : ℕ} {Z D X T F Q P : CMatrix d} {γ s : ℝ}

theorem proj_trace (hT : IsStarProjection T) : hsNorm T ^ 2 = (normalizedTrace T).re := by
  have e := projection_product_trace hT hT
  rw [hT.isIdempotentElem.eq] at e
  exact e.symm

private theorem young (hγ : 0 < γ) (a b : ℝ) :
    a * b ≤ γ / 8 * a ^ 2 + (2 / γ) * b ^ 2 := by
  field_simp
  nlinarith only [sq_nonneg (γ * a - 4 * b)]

variable [NeZero d]

theorem supported_trace (hT : IsStarProjection T) (hTD : T * D = D)
    (ht : normalizedTrace Z = normalizedTrace D)
    (hl : X ≤ Z) (hu : X ≤ s • (1 : CMatrix d)) (hγ : 0 < γ) :
    (normalizedTrace X).re ≤
      (s + γ / 8) * (normalizedTrace T).re + (2 / γ) * hsNorm (D - Z) ^ 2 := by
  have hi := normalizedTrace_mul_re_mono hT.nonneg hu
  rw [mul_smul_comm, mul_one, normalizedTrace_real_smul] at hi
  have ho := normalizedTrace_mul_re_mono hT.one_sub.nonneg hl
  rw [sub_mul, sub_mul, one_mul, one_mul, normalizedTrace_sub, normalizedTrace_sub,
    Complex.sub_re, Complex.sub_re, ht] at ho
  have he := ((le_abs_self _).trans (abs_normalizedTrace_pairing_re_le T (D - Z))).trans
    (young hγ _ _)
  rw [hT.isSelfAdjoint.star_eq, proj_trace hT, mul_sub, hTD, normalizedTrace_sub, Complex.sub_re] at he
  linarith only [hi, ho, he]

theorem rounded_trace (hD : 0 ≤ D) (hF : IsStarProjection F) (hr : D.rank ≤ F.rank)
    (hZ : 0 ≤ Z) (hZ1 : Z ≤ 1) (ht : normalizedTrace Z = normalizedTrace D)
    (hγ : 0 < γ) (hs : s ∈ Set.Icc γ (2 * γ)) :
    (normalizedTrace (Z - matrixSpectralCut Z s)⁺).re ≤
      (2 * γ + γ / 8) * (normalizedTrace F).re + (2 / γ) * hsNorm (D - Z) ^ 2 := by
  have htD := matrixRealSupport_isStarProjection D
  have htR := (matrix_cfc_rank_le hD.isSelfAdjoint.isHermitian
    (fun x => if x = 0 then 0 else 1) (by norm_num)).trans hr
  have hb := matrixProjection_rank_trace_mono htD hF htR
  have ⟨hlo,hhi⟩ := cut_rounding hZ hZ1 (hγ.le.trans hs.1)
  refine (supported_trace htD (matrixRealSupport_mul hD.isSelfAdjoint.isHermitian)
    ht hlo (hhi.trans (smul_le_smul_of_nonneg_right hs.2 zero_le_one)) hγ).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) le_rfl

omit [NeZero d] in
theorem rounded_trim_trace (hZ : 0 ≤ Z) (hQ : IsStarProjection Q) (hP : IsStarProjection P)
    (hle : P ≤ Q) :
    (normalizedTrace (Z - P)⁺).re ≤ (normalizedTrace (Z - Q)⁺).re + (normalizedTrace (Q - P)).re := by
  have he := normalizedTrace_posPart_add_le (hZ.isSelfAdjoint.sub hQ.isSelfAdjoint)
    (hQ.isSelfAdjoint.sub hP.isSelfAdjoint)
  rw [sub_add_sub_cancel, (CFC.posPart_eq_self _).mpr (sub_nonneg.mpr hle)] at he
  exact he

end MIPStar.Connes.SmoothCover
