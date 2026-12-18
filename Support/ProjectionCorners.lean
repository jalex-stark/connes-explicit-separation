module

public import Support.ProjectionFrame

/-! # Orthogonality of matrix corners -/

@[expose] public section

namespace MIPStar.Connes.MatrixKit
open Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

theorem matrixCorner_cross_mul
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E F X Y : Matrix ι ι ℂ}
    (hX : X * E = X) (hY : F * Y = Y) (hEF : E * F = 0) : X * Y = 0 := by
  rw [← hX, ← hY, ← mul_assoc, mul_assoc X E, hEF, mul_zero, zero_mul]

theorem matrixCorner_gram_support {q X : Matrix ι ι ℂ} (hq : IsStarProjection q)
    (hi : Xᴴ * X = q) (hf : X * Xᴴ = q) : q * X = X ∧ X * q = X := by
  have hx : X * q = X := by
    rw [← hi]
    exact matrixPartialIsometry_mul_initial (by rw [hi]; exact hq)
  exact ⟨by rw [← hf, mul_assoc, hi, hx], hx⟩

theorem matrixCorner_sum_block_left
    {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (E X : μ → Matrix ι ι ℂ)
    (horth : Pairwise (fun i j => E i * E j = 0)) (hleft : ∀ i, E i * X i = X i) (j : μ) :
    E j * (∑ i, X i) = X j := by
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem j (mem_univ _), hleft]
  intro i _ hij
  rw [← hleft i, ← mul_assoc, horth hij.symm, zero_mul]

theorem matrixCorner_sum_block_right
    {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (E X : μ → Matrix ι ι ℂ)
    (horth : Pairwise (fun i j => E i * E j = 0)) (hright : ∀ i, X i * E i = X i) (j : μ) :
    (∑ i, X i) * E j = X j := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem j (mem_univ _), hright]
  intro i _ hij
  rw [← hright i, mul_assoc, horth hij, mul_zero]

theorem matrixCorner_sum_gram (E X : μ → Matrix ι ι ℂ)
    (hE : ∀ i, IsStarProjection (E i)) (horth : Pairwise (fun i j => E i * E j = 0))
    (hleft : ∀ i, E i * X i = X i) :
    (∑ i, X i)ᴴ * (∑ i, X i) = ∑ i, (X i)ᴴ * X i := by
  rw [Matrix.conjTranspose_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have h : (X i)ᴴ * E i = (X i)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, show (E i)ᴴ = E i from (hE i).isSelfAdjoint.star_eq]
      using congrArg Matrix.conjTranspose (hleft i)
  rw [← h, mul_assoc, matrixCorner_sum_block_left E X horth hleft, h]

theorem matrixCorner_sum_mem_unitary (E X : μ → Matrix ι ι ℂ)
    (hE : ∀ i, IsStarProjection (E i)) (horth : Pairwise (fun i j => E i * E j = 0))
    (hsum : ∑ i, E i = 1) (hi : ∀ i, (X i)ᴴ * X i = E i) (hf : ∀ i, X i * (X i)ᴴ = E i) :
    (∑ i, X i) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    matrixCorner_sum_gram E X hE horth (fun i ↦ (matrixCorner_gram_support (hE i) (hi i) (hf i)).1)]
  simp only [hi, hsum]

theorem rectHSNorm_orthogonal_sum_sq
    {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    (r : Nat) (X : μ → Matrix ι ι ℂ)
    (horth : Pairwise (fun i j => (X i)ᴴ * X j = 0)) :
    rectHSNorm r (∑ i, X i) ^ 2 = ∑ i, rectHSNorm r (X i) ^ 2 := by
  simp only [← matrixTraceReal_gram]
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, matrixTraceReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i (mem_univ _) (fun j _ h ↦ horth h.symm)]

open scoped Matrix.Norms.L2Operator CStarAlgebra

private theorem contraction_iff {d : ℕ} (X : CMatrix d) :
    matrixOpNorm X ≤ 1 ↔ star X * X ≤ 1 := by
  letI : CStarAlgebra (CMatrix d) := {}
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg (star X * X) (star_mul_self_nonneg X),
    CStarRing.norm_star_mul_self, ← sq, sq_le_one_iff₀ (norm_nonneg X)]
  rfl

theorem matrixContraction_gram_le_support {d : Nat} (Q X : CMatrix d)
    (hQ : IsStarProjection Q) (hr : X * Q = X) (hn : matrixOpNorm X ≤ 1) :
    star X * X ≤ Q := by
  have h := star_left_conjugate_le_conjugate ((contraction_iff X).mp hn) Q
  rw [mul_assoc _ _ Q, mul_assoc, ← mul_assoc (star Q), ← star_mul, hr, mul_one, hQ.isSelfAdjoint.star_eq,
    hQ.isIdempotentElem.eq] at h
  exact h

theorem matrixOrthogonalRectangles_sum_contraction {d : Nat} (P Q X : μ → CMatrix d)
    (hP : ∀ i, IsStarProjection (P i)) (hQ : ∀ i, IsStarProjection (Q i))
    (horthP : Pairwise (fun i j => P i * P j = 0))
    (horthQ : Pairwise (fun i j => Q i * Q j = 0))
    (hl : ∀ i, P i * X i = X i) (hr : ∀ i, X i * Q i = X i)
    (hn : ∀ i, matrixOpNorm (X i) ≤ 1) : matrixOpNorm (∑ i, X i) ≤ 1 := by
  rw [contraction_iff, Matrix.star_eq_conjTranspose,
    matrixCorner_sum_gram P X hP horthP hl]
  exact (Finset.sum_le_sum fun i _ ↦ matrixContraction_gram_le_support (Q i) (X i)
    (hQ i) (hr i) (hn i)).trans (matrixProjection_sum Q hQ horthQ).le_one

theorem matrixOrthogonalRectangles_sum_hsNorm_sq {d : Nat} (P X : μ → CMatrix d)
    (hP : ∀ i, IsStarProjection (P i)) (horthP : Pairwise (fun i j => P i * P j = 0))
    (hl : ∀ i, P i * X i = X i) : hsNorm (∑ i, X i) ^ 2 = ∑ i, hsNorm (X i) ^ 2 := by
  simp only [← rectHSNorm_eq_hsNorm, ← matrixTraceReal_gram]
  rw [matrixCorner_sum_gram P X hP horthP hl, matrixTraceReal_sum]

end MIPStar.Connes.MatrixKit
