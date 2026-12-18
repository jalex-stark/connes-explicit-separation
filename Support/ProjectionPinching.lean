module

public import Support.ProjectionCorners

/-! # Pinching and commutator identities -/

@[expose] public section

namespace MIPStar.Connes.MatrixKit
open Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

noncomputable def matrixBlockPinch (E : μ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ i, E i * X * E i

omit [DecidableEq ι] in
private theorem corner_left {P : Matrix ι ι ℂ} (hp : IsStarProjection P) (X : Matrix ι ι ℂ) :
    P * (P * X * P) = P * X * P := by
  rw [← mul_assoc, ← mul_assoc, hp.isIdempotentElem.eq]

omit [DecidableEq ι] in
private theorem corner_right {P : Matrix ι ι ℂ} (hp : IsStarProjection P) (X : Matrix ι ι ℂ) :
    P * X * P * P = P * X * P := by
  rw [mul_assoc, hp.isIdempotentElem.eq]

theorem matrixBlockPinch_idempotent (E : μ → Matrix ι ι ℂ)
    (hE : ∀ i, IsStarProjection (E i)) (horth : ∀ i j, i ≠ j → E i * E j = 0)
    (X : Matrix ι ι ℂ) : matrixBlockPinch E (matrixBlockPinch E X) = matrixBlockPinch E X := by
  have ho : Pairwise (fun i j ↦ E i * E j = 0) := fun i j ↦ horth i j
  unfold matrixBlockPinch
  apply sum_congr rfl
  intro j _
  rw [matrixCorner_sum_block_left E (fun i ↦ E i * X * E i) ho
    (fun i ↦ corner_left (hE i) X), corner_right (hE j)]

theorem matrixBlockPinch_trace_pairing
    {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (r : Nat) (E : μ → Matrix ι ι ℂ) (X Y : Matrix ι ι ℂ) :
    matrixTraceReal r (matrixBlockPinch E X * Y) = matrixTraceReal r (X * matrixBlockPinch E Y) := by
  rw [matrixBlockPinch, matrixBlockPinch, Finset.sum_mul, Finset.mul_sum, matrixTraceReal_sum,
    matrixTraceReal_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc (E j * X), mul_assoc (E j) X, matrixTraceReal_mul_comm r (E j)]
  simp only [mul_assoc]

theorem matrixUnitary_compression_gram_le (U : Matrix.unitaryGroup ι ℂ) {q : Matrix ι ι ℂ}
    (hq : IsStarProjection q) : (q * U.val * q)ᴴ * (q * U.val * q) ≤ q := by
  let A := U.val * q
  have ha : star A * A = q := by
    unfold A
    rw [star_mul, mul_assoc, ← mul_assoc (star U.val), U.property.1, one_mul,
      hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq]
  rw [mul_assoc q]
  change star (q * A) * (q * A) ≤ q
  rw [star_mul, hq.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc _ q q, hq.isIdempotentElem.eq]
  simpa only [mul_one, ha] using star_left_conjugate_le_conjugate hq.le_one A

theorem rectHSNorm_unitary_bad_corner_le (r : Nat) (U : Matrix.unitaryGroup ι ℂ)
    {q : Matrix ι ι ℂ} (hq : IsStarProjection q) :
    rectHSNorm r (q - q * U.val * q) ^ 2 ≤ 4 * matrixTraceReal r q := by
  have ht := matrixTraceReal_mono r (matrixUnitary_compression_gram_le U hq)
  apply (rectHSNorm_sub_sq_le r _ _).trans
  rw [← matrixTraceReal_gram, ← matrixTraceReal_gram, show qᴴ = q from hq.isSelfAdjoint.star_eq,
    hq.isIdempotentElem.eq]
  linarith

omit [DecidableEq ι] in
/-- A compression pairs with the original matrix as it does with itself. -/
private theorem corner_pairing (r : ℕ) {P : Matrix ι ι ℂ} (hp : IsStarProjection P)
    (X : Matrix ι ι ℂ) :
    matrixTraceReal r (Xᴴ * (P * X * P)) =
      matrixTraceReal r ((P * X * P)ᴴ * (P * X * P)) := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, show Pᴴ = P from hp.isSelfAdjoint.star_eq,
    mul_assoc P (Xᴴ * P), mul_assoc Xᴴ P, corner_left hp X,
    matrixTraceReal_mul_comm r P, mul_assoc Xᴴ, corner_right hp X]

theorem rectHSNorm_unitary_pinching_defect_sum (r : Nat) (E : μ → Matrix ι ι ℂ)
    (hE : ∀ i, IsStarProjection (E i)) (horth : Pairwise (fun i j => E i * E j = 0))
    (hsum : ∑ i, E i = 1) (U : Matrix.unitaryGroup ι ℂ) :
    rectHSNorm r (U.val - matrixBlockPinch E U.val) ^ 2 =
      ∑ i, matrixTraceReal r (E i - (E i * U.val * E i)ᴴ * (E i * U.val * E i)) := by
  let T (i : μ) := E i * U.val * E i
  have ht (i : μ) : E i * T i = T i := corner_left (hE i) _
  have hu : U.valᴴ * U.val = 1 := U.property.1
  change rectHSNorm r (U.val - ∑ i, T i) ^ 2 = _
  rw [rectHSNorm_sub_sq, hu, matrixCorner_sum_gram E T hE horth ht, Finset.mul_sum,
    matrixTraceReal_sum, matrixTraceReal_sum, ← hsum, matrixTraceReal_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold T
  rw [corner_pairing r (hE i), matrixTraceReal_sub]
  ring

theorem rectHSNorm_unitary_pinching_commutator_sum (r : Nat) (E : μ → Matrix ι ι ℂ)
    (hE : ∀ i, IsStarProjection (E i)) (horth : Pairwise (fun i j => E i * E j = 0))
    (hsum : ∑ i, E i = 1) (U : Matrix.unitaryGroup ι ℂ) :
    (∑ i, rectHSNorm r (U.val * E i - E i * U.val) ^ 2) =
      2 * rectHSNorm r (U.val - matrixBlockPinch E U.val) ^ 2 := by
  rw [rectHSNorm_unitary_pinching_defect_sum r E hE horth hsum, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  have hi : (E i)ᴴ = E i := (hE i).isSelfAdjoint.star_eq
  have hu : matrixTraceReal r ((U.val * E i)ᴴ * (E i * U.val)) =
      matrixTraceReal r ((E i * U.val * E i)ᴴ * (E i * U.val * E i)) := by
    rw [← corner_pairing r (hE i), Matrix.conjTranspose_mul, hi, mul_assoc,
      matrixTraceReal_mul_comm r (E i), mul_assoc U.valᴴ]
  rw [rectHSNorm_sub_sq, hu, matrixTraceReal_gram, matrixTraceReal_gram,
    rectHSNorm_unitary_mul, rectHSNorm_mul_unitary, ← matrixTraceReal_gram, hi,
    (hE i).isIdempotentElem.eq, matrixTraceReal_sub]
  ring

end MIPStar.Connes.MatrixKit
