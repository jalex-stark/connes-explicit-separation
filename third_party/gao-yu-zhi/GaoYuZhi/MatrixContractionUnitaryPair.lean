/- Gao–Yu–Zhi, ThomGame/Analysis/MatrixContractionUnitaryPair.lean
   GYZ 714041680d5a7125d0f475d63241e433fce65713. Lean 4.28 port, see README.md. -/
module

public import GaoYuZhi.MatrixKit.Extras
public import GaoYuZhi.MatrixPolarSupport
public import GaoYuZhi.MatrixProjectionMixing
public import GaoYuZhi.MatrixResolventDerivative

/-!
# A matrix contraction as the average of two actual unitaries

Complete its polar factor, and multiply by the two unitaries
`abs X ± I sqrt (1 - abs X ^ 2)`. Each squared Hilbert--Schmidt
error is exactly the normalized trace of `1 - X*X`.
-/

@[expose] public section
namespace MIPStar.Connes.AltPort

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrixRectAbs_le_one_of_gram_le_one {X : Matrix ι ι ℂ} (hX : Xᴴ * X ≤ 1) :
    matrixRectAbs X ≤ 1 := by
  simpa only [matrixRectAbs, CFC.sqrt_one] using
    matrix_sqrt_mono (Matrix.posSemidef_conjTranspose_mul_self X).nonneg hX

theorem exists_matrixContraction_unitary_pair (r : Nat) {X : Matrix ι ι ℂ}
    (hX : Xᴴ * X ≤ 1) :
    ∃ V W : Matrix.unitaryGroup ι ℂ,
      V.val + W.val = (2 : ℂ) • X ∧
      rectHSNorm r (V.val - X) ^ 2 = matrixTraceReal r (1 - Xᴴ * X) ∧
      rectHSNorm r (W.val - X) ^ 2 = matrixTraceReal r (1 - Xᴴ * X) := by
  obtain ⟨Z, hZi, hZf, hZX⟩ := exists_matrixPolar_completion
    (X := X) (IsStarProjection.one (R := Matrix ι ι ℂ)) (IsStarProjection.one (R := Matrix ι ι ℂ))
    rfl (Matrix.mul_one X) (Matrix.one_mul X)
  let U : Matrix.unitaryGroup ι ℂ := ⟨Z, ⟨hZi, hZf⟩⟩
  set A : Matrix ι ι ℂ := matrixRectAbs X
  have hA0 : 0 ≤ A := matrixRectAbs_nonneg X
  have hA1 : A ≤ 1 := matrixRectAbs_le_one_of_gram_le_one hX
  have hAsq : A * A = Xᴴ * X := matrixRectAbs_mul_self X
  have hD : 0 ≤ 1 - A * A := by rw [hAsq]; exact sub_nonneg.mpr hX
  set B : Matrix ι ι ℂ := CFC.sqrt (1 - A * A)
  have hB0 : 0 ≤ B := CFC.sqrt_nonneg (1 - A * A)
  have hBsq : B * B = 1 - A * A := CFC.sqrt_mul_sqrt_self (1 - A * A) hD
  have hAB : A * B = B * A := by
    let f : ℝ → ℝ := fun t => Real.sqrt (1 - t * t)
    have hB_cfc : B = cfc f A := by
      have h0 : 0 ≤ cfc f A := cfc_nonneg fun t _ => Real.sqrt_nonneg _
      refine (CFC.sqrt_eq_iff (1 - A * A) (cfc f A) hD h0).mpr ?_
      rw [← cfc_mul (a := A) f f (A.finite_real_spectrum.continuousOn _)
        (A.finite_real_spectrum.continuousOn _)]
      have hsq : cfc (fun t : ℝ => f t * f t) A = cfc (fun t : ℝ => 1 - t * t) A := by
        refine cfc_congr fun t ht => ?_
        have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA0 ht
        have ht1 : t ≤ 1 := (CFC.le_one_iff (R := ℝ) A).mp hA1 t ht
        exact Real.mul_self_sqrt (by nlinarith)
      rw [hsq, cfc_sub (a := A) (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t * t)
        continuous_const.continuousOn (A.finite_real_spectrum.continuousOn _),
        cfc_const_one ℝ A hA0.isSelfAdjoint,
        cfc_mul (a := A) (fun t : ℝ => t) (fun t : ℝ => t)
          continuous_id.continuousOn continuous_id.continuousOn,
        cfc_id' ℝ A hA0.isSelfAdjoint]
    rw [hB_cfc]
    calc A * cfc f A = cfc (fun t : ℝ => t) A * cfc f A := by rw [cfc_id' ℝ A hA0.isSelfAdjoint]
      _ = cfc (fun t => t * f t) A := (cfc_mul (a := A) (fun t : ℝ => t) f
          continuous_id.continuousOn (A.finite_real_spectrum.continuousOn _)).symm
      _ = cfc (fun t => f t * t) A := cfc_congr fun t _ => mul_comm _ _
      _ = cfc f A * cfc (fun t : ℝ => t) A := cfc_mul (a := A) f (fun t : ℝ => t)
          (A.finite_real_spectrum.continuousOn _) continuous_id.continuousOn
      _ = cfc f A * A := by rw [cfc_id' ℝ A hA0.isSelfAdjoint]
  have hT_mem : A + Complex.I • B ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_I, hA0.isSelfAdjoint.isHermitian.eq, hB0.isSelfAdjoint.isHermitian.eq,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul,
      mul_neg, Complex.I_mul_I, neg_neg, one_smul, hAB, hBsq]
    rw [neg_smul]; abel
  let T : Matrix.unitaryGroup ι ℂ := ⟨A + Complex.I • B, hT_mem⟩
  have hUA : U.val * A = X := by
    show Z * A = X
    rw [← hZX, ← Matrix.mul_assoc, hZf, Matrix.one_mul]
  have hT : T.val = A + Complex.I • B := rfl
  have hTm : (star T).val = A - Complex.I • B := by
    change (A + Complex.I • B)ᴴ = A - Complex.I • B
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_I, hA0.isSelfAdjoint.isHermitian.eq, hB0.isSelfAdjoint.isHermitian.eq,
      neg_smul, sub_eq_add_neg]
  have hsum : T.val + (star T).val = (2 : ℂ) • A := by
    rw [hT, hTm, two_smul]; abel
  have hdist : rectHSNorm r (T.val - A) ^ 2 = matrixTraceReal r (1 - Xᴴ * X) := by
    rw [hT, add_sub_cancel_left, rectHSNorm_smul, Complex.norm_I, one_mul, ← matrixTraceReal_gram,
      hB0.isSelfAdjoint.isHermitian.eq, hBsq, hAsq]
  have hdistStar : rectHSNorm r ((star T).val - A) ^ 2 =
      matrixTraceReal r (1 - Xᴴ * X) := by
    have he : (star T).val - A = (T.val - A)ᴴ := by
      rw [hT, hTm, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_I, hA0.isSelfAdjoint.isHermitian.eq,
        hB0.isSelfAdjoint.isHermitian.eq, neg_smul]
      abel
    rw [he, rectHSNorm_conjTranspose, hdist]
  refine ⟨U * T, U * star T, ?_, ?_, ?_⟩
  · change U.val * T.val + U.val * (star T).val = _
    rw [← Matrix.mul_add, hsum, Matrix.mul_smul, hUA]
  · change rectHSNorm r (U.val * T.val - X) ^ 2 = _
    rw [← hUA, ← Matrix.mul_sub, rectHSNorm_unitary_mul, hdist, hUA]
  · change rectHSNorm r (U.val * (star T).val - X) ^ 2 = _
    rw [← hUA, ← Matrix.mul_sub, rectHSNorm_unitary_mul, hdistStar, hUA]

end MIPStar.Connes.AltPort
