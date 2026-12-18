module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Tactic.Ring

/-!
# Normalized matrix geometry

We use one rectangular norm throughout. Its comparison with Mathlib's
Frobenius norm works even when the normalizing rank is zero. Trace identities,
the square norm, and the bi-invariant unitary distance are consequences.
-/

@[expose] public section

namespace MIPStar.Connes.MatrixKit

open Finset
open scoped BigOperators Matrix MatrixOrder ComplexOrder

/-- Square matrices indexed by a fixed finite ordinal. -/
abbrev CMatrix (d : Nat) := Matrix (Fin d) (Fin d) ℂ

/-- The unitary group in dimension `d`. -/
abbrev UnitaryMatrix (d : Nat) := Matrix.unitaryGroup (Fin d) ℂ

section Rectangular

variable {ι κ ν ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype ι'] [Fintype κ']

/-- Real part of the trace, normalized by a chosen rank. -/
noncomputable def matrixTraceReal (r : Nat) (A : Matrix ι ι ℂ) : ℝ := A.trace.re / (r : ℝ)

/-- Hilbert–Schmidt norm relative to the reference rank `r`. -/
noncomputable def rectHSNorm (r : Nat) (A : Matrix ι κ ℂ) : ℝ :=
  Real.sqrt ((∑ i, ∑ j, ‖A i j‖ ^ 2) / (r : ℝ))

section Frobenius
open scoped Matrix.Norms.Frobenius

/-- Normalization rescales Mathlib's usual norm by a constant. -/
theorem rectHSNorm_frobenius (r : ℕ) (A : Matrix ι κ ℂ) :
    rectHSNorm r A = ‖A‖ / Real.sqrt r := by
  simp only [rectHSNorm, Matrix.frobenius_norm_def, Real.rpow_two]
  rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow]

theorem rectHSNorm_nonneg (r : Nat) (A : Matrix ι κ ℂ) : 0 ≤ rectHSNorm r A :=
  Real.sqrt_nonneg _

@[simp] theorem rectHSNorm_zero (r : Nat) : rectHSNorm r (0 : Matrix ι κ ℂ) = 0 := by
  rw [rectHSNorm_frobenius, norm_zero, zero_div]

theorem rectHSNorm_sq (r : Nat) (A : Matrix ι κ ℂ) :
    rectHSNorm r A ^ 2 = (∑ i, ∑ j, ‖A i j‖ ^ 2) / (r : ℝ) :=
  Real.sq_sqrt (by positivity)

@[simp] theorem rectHSNorm_neg (r : Nat) (A : Matrix ι κ ℂ) :
    rectHSNorm r (-A) = rectHSNorm r A := by
  simp only [rectHSNorm_frobenius, norm_neg]

theorem rectHSNorm_sub_comm (r : Nat) (A B : Matrix ι κ ℂ) :
    rectHSNorm r (A - B) = rectHSNorm r (B - A) := by
  simp only [rectHSNorm_frobenius, norm_sub_rev B A]

@[simp] theorem rectHSNorm_smul (r : Nat) (c : ℂ) (A : Matrix ι κ ℂ) :
    rectHSNorm r (c • A) = ‖c‖ * rectHSNorm r A := by
  simp only [rectHSNorm_frobenius, norm_smul, mul_div_assoc]

@[simp] theorem rectHSNorm_conjTranspose (r : Nat) (A : Matrix ι κ ℂ) :
    rectHSNorm r Aᴴ = rectHSNorm r A := by
  simp only [rectHSNorm_frobenius, Matrix.frobenius_norm_conjTranspose]

theorem rectHSNorm_eq_zero_iff {r : Nat} (hr : 0 < r) (A : Matrix ι κ ℂ) :
    rectHSNorm r A = 0 ↔ A = 0 := by
  rw [rectHSNorm_frobenius, div_eq_zero_iff]
  have pos : 0 < Real.sqrt r := by positivity
  simp [pos.ne']

theorem rectHSNorm_add_le (r : Nat) (A B : Matrix ι κ ℂ) :
    rectHSNorm r (A + B) ≤ rectHSNorm r A + rectHSNorm r B := by
  simp only [rectHSNorm_frobenius, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

end Frobenius

theorem rectHSNorm_add_sq_le (r : Nat) (X Y : Matrix ι κ ℂ) :
    rectHSNorm r (X + Y) ^ 2 ≤ 2 * rectHSNorm r X ^ 2 + 2 * rectHSNorm r Y ^ 2 := by
  have h := (sq_le_sq₀ (rectHSNorm_nonneg r (X + Y))
    (add_nonneg (rectHSNorm_nonneg r X) (rectHSNorm_nonneg r Y))).mpr (rectHSNorm_add_le r X Y)
  linarith only [h, sq_nonneg (rectHSNorm r X - rectHSNorm r Y)]

theorem rectHSNorm_sub_sq_le (r : Nat) (X Y : Matrix ι κ ℂ) :
    rectHSNorm r (X - Y) ^ 2 ≤ 2 * rectHSNorm r X ^ 2 + 2 * rectHSNorm r Y ^ 2 := by
  simpa only [sub_eq_add_neg, rectHSNorm_neg] using rectHSNorm_add_sq_le r X (-Y)

/-- Entrywise formula for the trace of a rectangular Gram matrix. -/
theorem rect_gram_complex (A : Matrix ι κ ℂ) :
    (Aᴴ * A).trace = ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_comm, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow]

theorem rect_trace_gram_re (A : Matrix ι κ ℂ) : (Aᴴ * A).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [rect_gram_complex, Complex.ofReal_re]

theorem rectHSNorm_eq_sqrt_gram (r : Nat) (A : Matrix ι κ ℂ) :
    rectHSNorm r A = Real.sqrt ((Aᴴ * A).trace.re / (r : ℝ)) := by
  rw [rect_trace_gram_re, rectHSNorm]

@[simp] theorem matrixTraceReal_zero (r : Nat) : matrixTraceReal r (0 : Matrix ι ι ℂ) = 0 := by
  simp [matrixTraceReal]

@[simp] theorem matrixTraceReal_add (r : Nat) (A B : Matrix ι ι ℂ) :
    matrixTraceReal r (A + B) = matrixTraceReal r A + matrixTraceReal r B := by
  simp only [matrixTraceReal, Matrix.trace_add, Complex.add_re, add_div]

@[simp] theorem matrixTraceReal_sub (r : Nat) (A B : Matrix ι ι ℂ) :
    matrixTraceReal r (A - B) = matrixTraceReal r A - matrixTraceReal r B := by
  simp only [matrixTraceReal, Matrix.trace_sub, Complex.sub_re, sub_div]

@[simp] theorem matrixTraceReal_sum {μ : Type*} (r : Nat) (s : Finset μ) (A : μ → Matrix ι ι ℂ) :
    matrixTraceReal r (∑ i ∈ s, A i) = ∑ i ∈ s, matrixTraceReal r (A i) := by
  simp only [matrixTraceReal, Matrix.trace_sum, Complex.re_sum, sum_div]

@[simp] theorem matrixTraceReal_real_smul (r : Nat) (c : ℝ) (A : Matrix ι ι ℂ) :
    matrixTraceReal r (c • A) = c * matrixTraceReal r A := by
  simp only [matrixTraceReal, Matrix.trace_smul, Complex.smul_re, smul_eq_mul,
    mul_div_assoc]

theorem matrixTraceReal_mul_comm (r : Nat) (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) :
    matrixTraceReal r (A * B) = matrixTraceReal r (B * A) := by
  rw [matrixTraceReal, matrixTraceReal, Matrix.trace_mul_comm]

theorem matrixTraceReal_conjTranspose (r : Nat) (A : Matrix ι ι ℂ) :
    matrixTraceReal r Aᴴ = matrixTraceReal r A := by
  simp [matrixTraceReal]

theorem matrixTraceReal_gram (r : Nat) (X : Matrix ι κ ℂ) :
    matrixTraceReal r (Xᴴ * X) = rectHSNorm r X ^ 2 := by
  rw [matrixTraceReal, rect_trace_gram_re, rectHSNorm_sq]

theorem matrixTraceReal_finalGram (r : Nat) (X : Matrix ι κ ℂ) :
    matrixTraceReal r (X * Xᴴ) = rectHSNorm r X ^ 2 := by
  rw [matrixTraceReal_mul_comm, matrixTraceReal_gram]

theorem rectHSNorm_sub_sq (r : Nat) (X Y : Matrix ι κ ℂ) :
    rectHSNorm r (X - Y) ^ 2 =
      matrixTraceReal r (Xᴴ * X) + matrixTraceReal r (Yᴴ * Y) - 2 * matrixTraceReal r (Xᴴ * Y) := by
  have symm : matrixTraceReal r (Yᴴ * X) = matrixTraceReal r (Xᴴ * Y) := by
    rw [← matrixTraceReal_conjTranspose r (Yᴴ * X), Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  rw [← matrixTraceReal_gram, Matrix.conjTranspose_sub, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub]
  simp only [matrixTraceReal_sub, symm]
  ring

theorem rectHSNorm_sub_sq_hermitian (r : Nat) {X Y : Matrix ι ι ℂ}
    (hX : Matrix.IsHermitian X) (hY : Matrix.IsHermitian Y) :
    rectHSNorm r (X - Y) ^ 2 =
      matrixTraceReal r (X * X) - 2 * matrixTraceReal r (X * Y) + matrixTraceReal r (Y * Y) := by
  rw [rectHSNorm_sub_sq, hX.eq, hY.eq]
  ring

theorem rectHSNorm_unitary_mul [DecidableEq ι] (r : Nat)
    (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι κ ℂ) :
    rectHSNorm r (U.val * A) = rectHSNorm r A := by
  have hu : U.valᴴ * U.val = 1 := U.property.1
  simp only [rectHSNorm_eq_sqrt_gram]
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ,
    hu, Matrix.one_mul]

theorem rectHSNorm_mul_unitary [DecidableEq κ] (r : Nat)
    (A : Matrix ι κ ℂ) (U : Matrix.unitaryGroup κ ℂ) :
    rectHSNorm r (A * U.val) = rectHSNorm r A := by
  rw [← rectHSNorm_conjTranspose, Matrix.conjTranspose_mul]
  change rectHSNorm r ((U⁻¹).val * Aᴴ) = _
  rw [rectHSNorm_unitary_mul, rectHSNorm_conjTranspose]

theorem rectHSNorm_two_unitaries [DecidableEq ι] [DecidableEq κ] (r : Nat)
    (U : Matrix.unitaryGroup ι ℂ) (V : Matrix.unitaryGroup κ ℂ) (A : Matrix ι κ ℂ) :
    rectHSNorm r (U.val * A * V.val) = rectHSNorm r A := by
  rw [rectHSNorm_mul_unitary, rectHSNorm_unitary_mul]

theorem rectHSNorm_reindex (r : Nat) (e : ι ≃ ι') (f : κ ≃ κ') (A : Matrix ι κ ℂ) :
    rectHSNorm r (Matrix.reindex e f A) = rectHSNorm r A := by
  unfold rectHSNorm
  congr 2
  apply Fintype.sum_equiv e.symm
  intro i
  exact Fintype.sum_equiv f.symm _ _ (fun _ => rfl)

theorem matrixTraceReal_nonneg [DecidableEq ι] (r : Nat) {A : Matrix ι ι ℂ} (hA : 0 ≤ A) :
    0 ≤ matrixTraceReal r A := by
  have pos := (Matrix.nonneg_iff_posSemidef.mp hA).trace_nonneg
  exact div_nonneg (Complex.nonneg_iff.mp pos).1 (Nat.cast_nonneg _)

theorem matrixTraceReal_mono [DecidableEq ι] (r : Nat) {A B : Matrix ι ι ℂ} (hAB : A ≤ B) :
    matrixTraceReal r A ≤ matrixTraceReal r B := by
  have h := matrixTraceReal_nonneg r (sub_nonneg.mpr hAB)
  rwa [matrixTraceReal_sub, sub_nonneg] at h

section Differentiation
open scoped Matrix.Norms.Frobenius

/-- The normalized real trace as a continuous functional. -/
noncomputable def matrixTraceRealCLM (r : Nat) : Matrix ι ι ℂ →L[ℝ] ℝ :=
  ({ toFun := matrixTraceReal r
     map_add' := matrixTraceReal_add r
     map_smul' := matrixTraceReal_real_smul r } :
    Matrix ι ι ℂ →ₗ[ℝ] ℝ).toContinuousLinearMap

theorem matrixTraceReal_hasDerivAt (r : Nat) {A : ℝ → Matrix ι ι ℂ} {B : Matrix ι ι ℂ} {s : ℝ}
    (hA : HasDerivAt A B s) :
    HasDerivAt (fun t => matrixTraceReal r (A t)) (matrixTraceReal r B) s := by
  let L : Matrix ι ι ℂ →L[ℝ] ℝ := matrixTraceRealCLM r
  change HasDerivAt (L ∘ A) (L B) s
  exact L.hasFDerivAt.comp_hasDerivAt s hA

end Differentiation
end Rectangular

/-! ## Square matrices, normalized by dimension -/

section Square
variable {d : ℕ}

/-- Normalized complex trace. -/
noncomputable def normalizedTrace {d : Nat} (A : CMatrix d) : ℂ := A.trace / (d : ℂ)

/-- Normalized Hilbert–Schmidt norm for a square matrix. -/
noncomputable def hsNorm {d : Nat} (A : CMatrix d) : ℝ :=
  Real.sqrt ((∑ i, ∑ j, ‖A i j‖ ^ 2) / (d : ℝ))

theorem rectHSNorm_eq_hsNorm {d : Nat} (A : CMatrix d) : rectHSNorm d A = hsNorm A :=
  rfl

theorem hsNorm_nonneg (A : CMatrix d) : 0 ≤ hsNorm A :=
  rectHSNorm_nonneg d A

@[simp] theorem hsNorm_zero : hsNorm (0 : CMatrix d) = 0 :=
  rectHSNorm_zero d

@[simp] theorem hsNorm_neg (A : CMatrix d) : hsNorm (-A) = hsNorm A :=
  rectHSNorm_neg d A

theorem hsNorm_sq (A : CMatrix d) : hsNorm A ^ 2 = (∑ i, ∑ j, ‖A i j‖ ^ 2) / (d : ℝ) :=
  rectHSNorm_sq d A

theorem hsNorm_sub_comm (A B : CMatrix d) : hsNorm (A - B) = hsNorm (B - A) :=
  rectHSNorm_sub_comm d A B

@[simp] theorem hsNorm_smul (c : ℂ) (A : CMatrix d) : hsNorm (c • A) = ‖c‖ * hsNorm A :=
  rectHSNorm_smul d c A

@[simp] theorem hsNorm_conjTranspose (A : CMatrix d) : hsNorm Aᴴ = hsNorm A :=
  rectHSNorm_conjTranspose d A

theorem trace_gram_re (A : CMatrix d) : (Aᴴ * A).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 :=
  rect_trace_gram_re A

theorem trace_gram_eq (A : CMatrix d) :
    (Aᴴ * A).trace = ((∑ i, ∑ j, ‖A i j‖ ^ 2 : ℝ) : ℂ) :=
  rect_gram_complex A

@[simp] theorem hsNorm_eq_zero_iff [NeZero d] (A : CMatrix d) : hsNorm A = 0 ↔ A = 0 :=
  rectHSNorm_eq_zero_iff (NeZero.pos d) A

theorem hsNorm_add_le (A B : CMatrix d) : hsNorm (A + B) ≤ hsNorm A + hsNorm B :=
  rectHSNorm_add_le d A B

theorem hsNorm_add_sq_le_two (X Y : CMatrix d) :
    hsNorm (X + Y) ^ 2 ≤ 2 * hsNorm X ^ 2 + 2 * hsNorm Y ^ 2 :=
  rectHSNorm_add_sq_le d X Y

theorem hsNorm_unitary_mul (U : UnitaryMatrix d) (A : CMatrix d) : hsNorm (U.val * A) = hsNorm A :=
  rectHSNorm_unitary_mul d U A

theorem hsNorm_mul_unitary (A : CMatrix d) (U : UnitaryMatrix d) : hsNorm (A * U.val) = hsNorm A :=
  rectHSNorm_mul_unitary d A U

theorem hsNorm_real_smul (t : ℝ) (A : CMatrix d) : hsNorm (t • A) = |t| * hsNorm A := by
  rw [← Complex.coe_smul, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- View the normalized trace as a complex linear functional. -/
private noncomputable def traceFunctional (d : ℕ) : CMatrix d →ₗ[ℂ] ℂ :=
  (d : ℂ)⁻¹ • Matrix.traceLinearMap (Fin d) ℂ ℂ

private theorem traceFunctional_apply (A : CMatrix d) :
    traceFunctional d A = normalizedTrace A := by
  change (d : ℂ)⁻¹ * A.trace = A.trace / (d : ℂ)
  rw [div_eq_inv_mul]

theorem normalizedTrace_re (A : CMatrix d) : (normalizedTrace A).re = A.trace.re / (d : ℝ) := by
  unfold normalizedTrace
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]

@[simp] theorem normalizedTrace_zero : normalizedTrace (0 : CMatrix d) = 0 := by
  simp only [← traceFunctional_apply, map_zero]

@[simp] theorem normalizedTrace_add (A B : CMatrix d) :
    normalizedTrace (A + B) = normalizedTrace A + normalizedTrace B := by
  simp only [← traceFunctional_apply, map_add]

@[simp] theorem normalizedTrace_sub (A B : CMatrix d) :
    normalizedTrace (A - B) = normalizedTrace A - normalizedTrace B := by
  simp only [← traceFunctional_apply, map_sub]

@[simp] theorem normalizedTrace_smul (c : ℂ) (A : CMatrix d) :
    normalizedTrace (c • A) = c * normalizedTrace A := by
  simp only [← traceFunctional_apply, map_smul, smul_eq_mul]

theorem normalizedTrace_sum {ι : Type*} (s : Finset ι) (X : ι → CMatrix d) :
    normalizedTrace (∑ i ∈ s, X i) = ∑ i ∈ s, normalizedTrace (X i) := by
  simp only [← traceFunctional_apply, map_sum]

theorem normalizedTrace_real_smul (c : ℝ) (A : CMatrix d) :
    (normalizedTrace (c • A)).re = c * (normalizedTrace A).re := by
  rw [normalizedTrace_re, normalizedTrace_re, Matrix.trace_smul, Complex.smul_re,
    smul_eq_mul, mul_div_assoc]

@[simp] theorem normalizedTrace_star (A : CMatrix d) :
    normalizedTrace (star A) = star (normalizedTrace A) := by
  change normalizedTrace Aᴴ = _
  simp only [normalizedTrace, Matrix.trace_conjTranspose, star_div₀, star_natCast]

theorem normalizedTrace_mul_comm (A B : CMatrix d) :
    normalizedTrace (A * B) = normalizedTrace (B * A) := by
  rw [normalizedTrace, normalizedTrace, Matrix.trace_mul_comm]

theorem normalizedTrace_gram (A : CMatrix d) :
    normalizedTrace (star A * A) = ((hsNorm A ^ 2 : ℝ) : ℂ) := by
  change normalizedTrace (Aᴴ * A) = _
  rw [normalizedTrace, trace_gram_eq, hsNorm_sq, Complex.ofReal_div, Complex.ofReal_natCast]

@[simp] theorem normalizedTrace_one [NeZero d] : normalizedTrace (1 : CMatrix d) = 1 := by
  simp [normalizedTrace, NeZero.ne d]

@[simp] theorem hsNorm_one [NeZero d] : hsNorm (1 : CMatrix d) = 1 := by
  have h := normalizedTrace_gram (1 : CMatrix d)
  rw [star_one, one_mul, normalizedTrace_one] at h
  have squared : hsNorm (1 : CMatrix d) ^ 2 = (1 : ℝ) ^ 2 :=
    Complex.ofReal_injective (by simpa using h.symm)
  exact (sq_eq_sq₀ (hsNorm_nonneg _) zero_le_one).mp squared

theorem normalizedTrace_nonneg {d : Nat} (X : CMatrix d) (hX : 0 ≤ X) :
    0 ≤ normalizedTrace X := by
  apply div_nonneg (Matrix.nonneg_iff_posSemidef.mp hX).trace_nonneg
  exact Nat.cast_nonneg _

theorem normalizedTrace_re_mono {d : Nat} {A B : CMatrix d} (hAB : A ≤ B) :
    (normalizedTrace A).re ≤ (normalizedTrace B).re := by
  rw [normalizedTrace_re, normalizedTrace_re]
  exact matrixTraceReal_mono d hAB

theorem normalizedTrace_mul_nonneg {d : Nat} (X Y : CMatrix d) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ normalizedTrace (X * Y) := by
  obtain ⟨T, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY
  rw [← mul_assoc, normalizedTrace_mul_comm, ← mul_assoc]
  exact normalizedTrace_nonneg _ (star_right_conjugate_nonneg hX T)

theorem normalizedTrace_mul_re_mono {d : Nat} {X A B : CMatrix d} (hX : 0 ≤ X) (hAB : A ≤ B) :
    (normalizedTrace (X * A)).re ≤ (normalizedTrace (X * B)).re := by
  have h := normalizedTrace_mul_nonneg X (B-A) hX (sub_nonneg.mpr hAB)
  rw [mul_sub, normalizedTrace_sub, sub_nonneg] at h
  exact (Complex.le_def.mp h).1

/-! ## Unitary distance -/

/-- Distance inherited from the normalized Hilbert–Schmidt norm. -/
noncomputable def unitaryDist (U V : UnitaryMatrix d) : ℝ := hsNorm (U.val - V.val)

/-- Distance to the identity. -/
noncomputable def unitaryLength (U : UnitaryMatrix d) : ℝ := unitaryDist U 1

theorem unitaryDist_nonneg (U V : UnitaryMatrix d) : 0 ≤ unitaryDist U V :=
  hsNorm_nonneg _

theorem unitaryDist_comm (U V : UnitaryMatrix d) : unitaryDist U V = unitaryDist V U :=
  hsNorm_sub_comm _ _

@[simp] theorem unitaryDist_self (U : UnitaryMatrix d) : unitaryDist U U = 0 := by
  simp [unitaryDist]

theorem unitaryDist_triangle (U V W : UnitaryMatrix d) :
    unitaryDist U W ≤ unitaryDist U V + unitaryDist V W := by
  simpa only [unitaryDist, sub_add_sub_cancel] using
    hsNorm_add_le (U.val - V.val) (V.val - W.val)

theorem unitaryDist_mul_left (U V W : UnitaryMatrix d) :
    unitaryDist (U * V) (U * W) = unitaryDist V W := by
  change hsNorm (U.val * V.val - U.val * W.val) = _
  rw [← mul_sub, hsNorm_unitary_mul]
  rfl

theorem unitaryDist_mul_right (U V W : UnitaryMatrix d) :
    unitaryDist (U * W) (V * W) = unitaryDist U V := by
  change hsNorm (U.val * W.val - V.val * W.val) = _
  rw [← sub_mul, hsNorm_mul_unitary]
  rfl

theorem unitaryDist_eq_length (U V : UnitaryMatrix d) :
    unitaryDist U V = unitaryLength (U * V⁻¹) := by
  simpa [unitaryLength] using (unitaryDist_mul_right U V V⁻¹).symm

theorem unitaryDist_le_two [NeZero d] (U V : UnitaryMatrix d) : unitaryDist U V ≤ 2 := by
  have hu (A : UnitaryMatrix d) : hsNorm A.val = 1 := by
    simpa only [mul_one, hsNorm_one] using hsNorm_unitary_mul A (1 : CMatrix d)
  simpa [unitaryDist, sub_eq_add_neg, hu, one_add_one_eq_two] using hsNorm_add_le U.val (-V.val)

theorem unitaryLength_neg_one [NeZero d] : unitaryLength (-1 : UnitaryMatrix d) = 2 := by
  change hsNorm (-(1 : CMatrix d) - 1) = 2
  rw [show -(1 : CMatrix d) - 1 = (-2 : ℝ) • (1 : CMatrix d) by
        rw [neg_smul, two_smul, neg_add, sub_eq_add_neg]]
  rw [hsNorm_real_smul, hsNorm_one]
  norm_num

end Square

/-! ## Doubling the index type -/

section Blocks
variable (d : Nat)

/-- Convert sum-indexed matrices to the usual ordinal indices. -/
noncomputable def matrixSumReindex :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ ≃⋆ₐ[ℝ] CMatrix (d + d) where
  __ := Matrix.reindexAlgEquiv ℝ ℂ finSumFinEquiv
  map_smul' _ _ := rfl
  map_star' A := by
    change Matrix.reindex _ _ Aᴴ = (Matrix.reindex _ _ A)ᴴ
    rw [Matrix.conjTranspose_reindex]

/-- A two-by-two block matrix. -/
noncomputable def matrixDoubleBlocks (A B C D : CMatrix d) : CMatrix (d + d) :=
  matrixSumReindex d (Matrix.fromBlocks A B C D)

theorem matrixDoubleBlocks_star (A B C D : CMatrix d) :
    star (matrixDoubleBlocks d A B C D) =
      matrixDoubleBlocks d (star A) (star C) (star B) (star D) := by
  unfold matrixDoubleBlocks
  rw [← map_star]
  apply congrArg
  exact Matrix.fromBlocks_conjTranspose _ _ _ _

theorem matrixDoubleBlocks_one : matrixDoubleBlocks d 1 0 0 1 = 1 := by
  simp only [matrixDoubleBlocks, Matrix.fromBlocks_one, map_one]

theorem matrixDoubleBlocks_sub (A B C D E F G H : CMatrix d) :
    matrixDoubleBlocks d A B C D - matrixDoubleBlocks d E F G H =
      matrixDoubleBlocks d (A - E) (B - F) (C - G) (D - H) := by
  unfold matrixDoubleBlocks
  rw [← map_sub]
  apply congrArg
  ext i j
  cases i <;> cases j <;> rfl

theorem matrixDoubleBlocks_mul (A B C D E F G H : CMatrix d) :
    matrixDoubleBlocks d A B C D * matrixDoubleBlocks d E F G H =
      matrixDoubleBlocks d (A * E + B * G) (A * F + B * H) (C * E + D * G) (C * F + D * H) := by
  unfold matrixDoubleBlocks
  rw [← map_mul, Matrix.fromBlocks_multiply]

theorem matrixDoubleBlocks_hsNorm_sq [NeZero d] (A B C D : CMatrix d) :
    hsNorm (matrixDoubleBlocks d A B C D) ^ 2 =
      (hsNorm A ^ 2 + hsNorm B ^ 2 + hsNorm C ^ 2 + hsNorm D ^ 2) / 2 := by
  let X := Matrix.fromBlocks A B C D
  change rectHSNorm (d+d) (Matrix.reindex finSumFinEquiv finSumFinEquiv X) ^ 2 = _
  rw [rectHSNorm_reindex, rectHSNorm_sq]
  simp only [X, hsNorm_sq, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    sum_add_distrib, Nat.cast_add]
  rw [← two_mul, div_mul_eq_div_div]
  ring

end Blocks

end MIPStar.Connes.MatrixKit
