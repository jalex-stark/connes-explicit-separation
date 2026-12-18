module

public import Support.Operator

/-!
# Commutators, orthogonality and overlap

The trace identities in this file use only the normalized matrix geometry.
-/

@[expose] public section

namespace MIPStar.Connes.MatrixKit

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra

variable {d : ℕ}

theorem hsNorm_commutator_mul_le (U A B : CMatrix d) :
    hsNorm (U * (A * B) - (A * B) * U) ≤
      hsNorm (U * A - A * U) * matrixOpNorm B + matrixOpNorm A * hsNorm (U * B - B * U) := by
  have split : U * (A * B) - A * B * U = (U * A - A * U) * B + A * (U * B - B * U) := by
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  rw [split]
  exact (hsNorm_add_le _ _).trans (add_le_add (hsNorm_mul_le_right _ _) (hsNorm_mul_le_left _ _))

theorem hsNorm_unitary_commutator_star (U : UnitaryMatrix d) (X : CMatrix d) :
    hsNorm (U.val * star X - star X * U.val) = hsNorm (U.val * X - X * U.val) := by
  have eq : U.val * star X - star X * U.val = U.val * star (U.val * X - X * U.val) * U.val := by
    rw [star_sub, star_mul, star_mul, mul_sub, sub_mul, mul_assoc, mul_assoc, ← mul_assoc U.val (star U.val)]
    simp only [U.property.1, U.property.2, mul_one, one_mul]
  rw [eq, hsNorm_mul_unitary, hsNorm_unitary_mul]
  exact hsNorm_conjTranspose _

theorem hsNorm_unitary_commutator_gram_le (U : UnitaryMatrix d) (X : CMatrix d)
    (hX : matrixOpNorm X ≤ 1) :
    hsNorm (U.val * (X * star X) - (X * star X) * U.val) ≤ 2 * hsNorm (U.val * X - X * U.val) := by
  apply (hsNorm_commutator_mul_le _ _ _).trans
  rw [matrixOpNorm_star, hsNorm_unitary_commutator_star, two_mul, mul_comm (matrixOpNorm X)]
  exact add_le_add (mul_le_of_le_one_right (hsNorm_nonneg _) hX)
    (mul_le_of_le_one_right (hsNorm_nonneg _) hX)

theorem matrixPartialIsometry_norm_le_one {X : CMatrix d}
    (hX : IsStarProjection (Xᴴ * X)) : matrixOpNorm X ≤ 1 := by
  change ‖X‖ ≤ 1
  apply (sq_le_one_iff₀ (norm_nonneg _)).mp
  rw [sq, ← CStarRing.norm_star_mul_self]
  change ‖Xᴴ * X‖ ≤ 1
  have h := CStarRing.norm_star_mul_self (x := Xᴴ * X)
  rw [hX.isSelfAdjoint.star_eq, hX.isIdempotentElem.eq] at h
  nlinarith

theorem normalizedTrace_pairing_smul (a b : ℂ) (X Y : CMatrix d) :
    normalizedTrace (star (a • X) * (b • Y)) = star a * b * normalizedTrace (star X * Y) := by
  rw [star_smul, smul_mul_assoc, mul_smul_comm, normalizedTrace_smul, normalizedTrace_smul,
    mul_assoc]

theorem exists_matrixHS_positive_rescaling [NeZero d] (X : CMatrix d) (hX : X ≠ 0)
    (M : ℝ) (hM : 0 < M) : ∃ a : ℝ, 0 < a ∧ hsNorm ((a : ℂ) • X) ^ 2 = M := by
  have hx : 0 < hsNorm X := lt_of_le_of_ne (hsNorm_nonneg _) (Ne.symm (mt (hsNorm_eq_zero_iff X).mp hX))
  have h := div_pos (Real.sqrt_pos.mpr hM) hx
  refine ⟨_, h, ?_⟩
  rw [Complex.coe_smul, hsNorm_real_smul, abs_of_pos h, div_mul_cancel₀ _ hx.ne',
    Real.sq_sqrt hM.le]

theorem normalizedTrace_selfAdjoint_real {A : CMatrix d} (hA : IsSelfAdjoint A) :
    ((normalizedTrace A).re : ℂ) = normalizedTrace A := by
  apply Complex.conj_eq_iff_re.mp
  change star (normalizedTrace A) = _
  rw [← normalizedTrace_star, hA.star_eq]

theorem matrix_selfAdjoint_center {A : CMatrix d} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (A - normalizedTrace A • 1) := by
  apply hA.sub
  change star (normalizedTrace A • (1 : CMatrix d)) = _
  rw [star_smul, ← normalizedTrace_star, hA.star_eq, star_one]

theorem hsNorm_selfAdjoint_add_I_smul_sq [NeZero d] {A B : CMatrix d}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    hsNorm (A + Complex.I • B) ^ 2 = hsNorm A ^ 2 + hsNorm B ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← normalizedTrace_gram, ← normalizedTrace_gram, ← normalizedTrace_gram]
  simp only [star_add, star_smul, hA.star_eq, hB.star_eq, Complex.star_def, Complex.conj_I,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, normalizedTrace_add, normalizedTrace_smul,
    normalizedTrace_mul_comm B A]
  linear_combination Complex.I_mul_I * (-normalizedTrace (B * B))

/-- Multiplying the commutator by `U*` on the right reduces the assertion
to orthogonality of the real and imaginary parts of the conjugation difference. -/
theorem hsNorm_commutator_re_im [NeZero d] (U : UnitaryMatrix d) {A B : CMatrix d}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    hsNorm (U.val * (A + Complex.I • B) - (A + Complex.I • B) * U.val) ^ 2 =
      hsNorm (U.val * A - A * U.val) ^ 2 + hsNorm (U.val * B - B * U.val) ^ 2 := by
  let Δ (X : CMatrix d) := U.val * X * star U.val - X
  have hs {X : CMatrix d} (hX : IsSelfAdjoint X) : IsSelfAdjoint (Δ X) := by
    exact (hX.conjugate U.val).sub hX
  have heq (X : CMatrix d) : hsNorm (U.val * X - X * U.val) = hsNorm (Δ X) := by
    rw [← hsNorm_mul_unitary _ (star U)]
    change hsNorm ((U.val * X - X * U.val) * star U.val) = _
    rw [sub_mul, mul_assoc X, U.property.2, mul_one]
  have hadd : Δ (A + Complex.I • B) = Δ A + Complex.I • Δ B := by
    simp only [Δ, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  rw [heq, heq, heq, hadd, hsNorm_selfAdjoint_add_I_smul_sq (hs hA) (hs hB)]

theorem hsNorm_center_selfAdjoint_add_I_smul_sq [NeZero d] {A B : CMatrix d}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    hsNorm ((A + Complex.I • B) - normalizedTrace (A + Complex.I • B) • 1) ^ 2 =
      hsNorm (A - normalizedTrace A • 1) ^ 2 + hsNorm (B - normalizedTrace B • 1) ^ 2 := by
  have center : (A + Complex.I • B) - normalizedTrace (A + Complex.I • B) • 1 =
      A - normalizedTrace A • 1 + Complex.I • (B - normalizedTrace B • 1) := by
    rw [normalizedTrace_add, normalizedTrace_smul, add_smul, mul_smul, smul_sub]
    abel
  rw [center, hsNorm_selfAdjoint_add_I_smul_sq (matrix_selfAdjoint_center hA)
    (matrix_selfAdjoint_center hB)]

theorem matrixTraceReal_projection_eq_zero_iff {ι : Type*} [Fintype ι] {r : ℕ} (hr : 0 < r)
    {P : Matrix ι ι ℂ} (hP : IsStarProjection P) : matrixTraceReal r P = 0 ↔ P = 0 := by
  classical
  have eq := matrixTraceReal_gram r P
  rw [show Pᴴ = P from hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq] at eq
  rw [eq, sq_eq_zero_iff, rectHSNorm_eq_zero_iff hr]

theorem matrixTraceReal_projection_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : 0 < r)
    {P : Matrix ι ι ℂ} (hP : IsStarProjection P) (hne : P ≠ 0) : 0 < matrixTraceReal r P :=
  lt_of_le_of_ne (matrixTraceReal_nonneg r hP.nonneg)
    (Ne.symm (mt (matrixTraceReal_projection_eq_zero_iff hr hP).mp hne))

theorem matrixProjection_overlap_trace {d : ℕ} {P A B : CMatrix d}
    (hP : IsStarProjection P) (hA : IsStarProjection A) (hB : IsStarProjection B)
    (hAP : A ≤ P) (hBP : B ≤ P) :
    (normalizedTrace A).re + (normalizedTrace B).re - (normalizedTrace P).re ≤
      (normalizedTrace (A * B)).re := by
  have ha := normalizedTrace_mul_re_mono hA.nonneg hAP
  have hb := normalizedTrace_mul_re_mono hB.nonneg hBP
  have hc := normalizedTrace_mul_re_mono (sub_nonneg.mpr hAP) hBP
  rw [hA.isIdempotentElem.eq] at ha
  rw [hB.isIdempotentElem.eq, normalizedTrace_mul_comm B P] at hb
  simp only [sub_mul, hP.isIdempotentElem.eq, normalizedTrace_sub, Complex.sub_re] at hc
  linarith

theorem hsNorm_star_mul_sq_trace {d : ℕ} (U V : CMatrix d) :
    hsNorm (star U * V) ^ 2 = (normalizedTrace ((U * star U) * (V * star V))).re := by
  suffices h : normalizedTrace ((U * star U) * (V * star V)) =
      normalizedTrace (star (star U * V) * (star U * V)) by
    rw [h, normalizedTrace_gram, Complex.ofReal_re]
  rw [star_mul, star_star, mul_assoc (star V), normalizedTrace_mul_comm (star V)]
  simp only [mul_assoc]

theorem matrixPartialIsometries_overlap_mass {d : ℕ} {P U V : CMatrix d}
    (hP : IsStarProjection P) (hU : IsStarProjection (U * star U))
    (hV : IsStarProjection (V * star V)) (hUP : U * star U ≤ P) (hVP : V * star V ≤ P) :
    hsNorm U ^ 2 + hsNorm V ^ 2 - (normalizedTrace P).re ≤ hsNorm (star U * V) ^ 2 := by
  have h := matrixProjection_overlap_trace hP hU hV hUP hVP
  rw [normalizedTrace_mul_comm U, normalizedTrace_mul_comm V, normalizedTrace_gram,
    normalizedTrace_gram, Complex.ofReal_re, Complex.ofReal_re] at h
  rwa [hsNorm_star_mul_sq_trace]

theorem norm_normalizedTrace_pairing_le {d : ℕ} [NeZero d] (X Y : CMatrix d) :
    ‖normalizedTrace (star X * Y)‖ ≤ hsNorm X * hsNorm Y :=
  trace_pairing_le X Y

theorem matrixOrthogonal_perturbed_pairing {d : ℕ} [NeZero d] (X Y U V : CMatrix d)
    (horth : normalizedTrace (star X * Y) = 0) :
    ‖normalizedTrace (star U * V)‖ ≤ hsNorm (U - X) * hsNorm V + hsNorm X * hsNorm (V - Y) := by
  have split : normalizedTrace (star U * V) =
      normalizedTrace (star (U - X) * V) + normalizedTrace (star X * (V - Y)) := by
    rw [star_sub, sub_mul, mul_sub, normalizedTrace_sub, normalizedTrace_sub, horth]
    abel
  rw [split]
  exact (norm_add_le _ _).trans (add_le_add (trace_pairing_le _ _) (trace_pairing_le _ _))

theorem matrixOrthogonal_close_pairing_sq {d : ℕ} [NeZero d] (X Y U V : CMatrix d) (rho M : ℝ)
    (hrho : 0 ≤ rho) (hM : 0 ≤ M) (horth : normalizedTrace (star X * Y) = 0)
    (hX : hsNorm X ^ 2 ≤ M) (hV : hsNorm V ^ 2 ≤ M)
    (hUX : hsNorm (U - X) ^ 2 ≤ 4 * rho * M) (hVY : hsNorm (V - Y) ^ 2 ≤ 4 * rho * M) :
    ‖normalizedTrace (star U * V)‖ ^ 2 ≤ 16 * rho * M ^ 2 := by
  have h := matrixOrthogonal_perturbed_pairing X Y U V horth
  apply ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).mpr h).trans
  refine add_sq_le.trans ?_
  rw [mul_pow, mul_pow]
  calc
    _ ≤ 2 * ((4 * rho * M * M) + (M * (4 * rho * M))) := by gcongr
    _ = _ := by ring

end MIPStar.Connes.MatrixKit
