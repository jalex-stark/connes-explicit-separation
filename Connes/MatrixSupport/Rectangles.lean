module

public import Connes.GyzInterface

/-!
# Orthogonal subspaces of matrix rectangles

The names match the submodule and rectangle API used by Gao, Yu and Zhi.
All projections below are Mathlib orthogonal projections after transporting
the finite matrix space by the equivalence already in MatrixKit.
-/

@[expose] public section
namespace MIPStar.Connes.MatrixSupport

open AltPort Finset Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

variable {d : ℕ}

theorem matrixRectangle_pairing_compress_left (P Q X Y : CMatrix d)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hXl : P * X = X) (hXr : X * Q = X) :
    normalizedTrace (star (P * Y * Q) * X) = normalizedTrace (star Y * X) := by
  rw [StarMul.star_mul, StarMul.star_mul, hQ.isSelfAdjoint.star_eq,
    hP.isSelfAdjoint.star_eq, mul_assoc, mul_assoc, hXl, normalizedTrace_mul_comm Q,
    mul_assoc, hXr]

theorem matrixOrthogonalRectangles_sum_hsNorm_sq_right {μ : Type*} [Fintype μ]
    (Q X : μ → CMatrix d) (hQ : ∀ i, IsStarProjection (Q i))
    (horth : Pairwise (fun i j => Q i * Q j = 0)) (hr : ∀ i, X i * Q i = X i) :
    hsNorm (∑ i, X i) ^ 2 = ∑ i, hsNorm (X i) ^ 2 := by
  classical
  have s (i) : Q i * (X i)ᴴ = (X i)ᴴ := by
    simpa only [conjTranspose_mul, (hQ i).isSelfAdjoint.isHermitian.eq] using
      congrArg Matrix.conjTranspose (hr i)
  simpa only [← Matrix.conjTranspose_sum, hsNorm_conjTranspose] using
    matrixOrthogonalRectangles_sum_hsNorm_sq Q (fun i => (X i)ᴴ) hQ horth s

theorem matrixRectangles_sum_hsNorm_sq {μ ν : Type*} [Fintype μ] [Fintype ν]
    (P : μ → CMatrix d) (Q : ν → CMatrix d) (X : μ → ν → CMatrix d)
    (hP : ∀ i, IsStarProjection (P i)) (hQ : ∀ j, IsStarProjection (Q j))
    (horthP : Pairwise (fun i j => P i * P j = 0))
    (horthQ : Pairwise (fun i j => Q i * Q j = 0))
    (hl : ∀ i j, P i * X i j = X i j) (hr : ∀ i j, X i j * Q j = X i j) :
    hsNorm (∑ i, ∑ j, X i j) ^ 2 = ∑ i, ∑ j, hsNorm (X i j) ^ 2 := by
  classical
  have row (i : μ) : P i * ∑ j, X i j = ∑ j, X i j := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => hl i j
  exact (matrixOrthogonalRectangles_sum_hsNorm_sq P _ hP horthP row).trans
    (sum_congr rfl fun i _ => matrixOrthogonalRectangles_sum_hsNorm_sq_right Q _ hQ horthQ (hr i))

theorem matrixRectangles_sum_compression {μ ν : Type*} [Fintype μ] [Fintype ν]
    (P : μ → CMatrix d) (Q : ν → CMatrix d) (X : CMatrix d) :
    (∑ i, ∑ j, P i * X * Q j) = (∑ i, P i) * X * (∑ j, Q j) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

variable [NeZero d]

@[simp] theorem matrixRectangleVector_norm (P Q X : CMatrix d)
    (hl : P * X = X) (hr : X * Q = X) : ‖matrixRectangleVector P Q X hl hr‖ = hsNorm X :=
  finiteMatrixHilbert_norm d X

theorem matrixRectangleHilbertMap_bound (F : CMatrix d →ₗ[ℂ] CMatrix d) (P Q : CMatrix d)
    (hinv : ∀ X ∈ matrixRectangleSubmodule P Q, F X ∈ matrixRectangleSubmodule P Q)
    (rho : ℝ) (hbound : ‖matrixRectangleHilbertMap F P Q hinv‖ ≤ rho)
    (X : CMatrix d) (hXl : P * X = X) (hXr : X * Q = X) :
    hsNorm (F X) ≤ rho * hsNorm X := by
  rw [← finiteMatrixHilbert_norm d (F X), ← finiteMatrixHilbert_norm d X]
  exact (matrixRectangleHilbertMap F P Q hinv).le_of_opNorm_le hbound
    (matrixRectangleVector P Q X hXl hXr)

theorem matrixSubmoduleTraceProjection_embedding (S : Submodule ℂ (CMatrix d)) (X : CMatrix d) :
    finiteMatrixHilbertEquiv d (matrixSubmoduleTraceProjection S X) =
      (S.map (finiteMatrixHilbertEquiv d).toLinearMap).starProjection
        (finiteMatrixHilbertEquiv d X) :=
  (finiteMatrixHilbertEquiv d).apply_symm_apply _

theorem matrixSubmoduleTraceProjection_mem (S : Submodule ℂ (CMatrix d)) (X : CMatrix d) :
    matrixSubmoduleTraceProjection S X ∈ S := by
  let e := finiteMatrixHilbertEquiv d
  have h := (S.map e.toLinearMap).starProjection_apply_mem (e X)
  rw [← matrixSubmoduleTraceProjection_embedding] at h
  obtain ⟨Y, hY, he⟩ := h
  exact e.injective he ▸ hY

theorem matrixSubmoduleTraceProjection_eq_self (S : Submodule ℂ (CMatrix d))
    (X : CMatrix d) (hX : X ∈ S) : matrixSubmoduleTraceProjection S X = X := by
  apply (finiteMatrixHilbertEquiv d).injective
  rw [matrixSubmoduleTraceProjection_embedding]
  exact Submodule.starProjection_eq_self_iff.mpr ⟨X, hX, rfl⟩

theorem matrixSubmoduleTraceProjection_hsNorm_le (S : Submodule ℂ (CMatrix d)) (X : CMatrix d) :
    hsNorm (matrixSubmoduleTraceProjection S X) ≤ hsNorm X := by
  rw [← finiteMatrixHilbert_norm, ← finiteMatrixHilbert_norm d X,
    matrixSubmoduleTraceProjection_embedding]
  exact Submodule.norm_starProjection_apply_le _ _

/-- The same line gives the same projection whether computed within the corner
or in the full matrix space. This includes the zero line. -/
theorem matrixRectangleLineProjection_apply_matrix (P Q W X : CMatrix d)
    (hWl : P * W = W) (hWr : W * Q = W) (hXl : P * X = X) (hXr : X * Q = X) :
    (finiteMatrixHilbertEquiv d).symm
      ((matrixRectangleLineProjection P Q W hWl hWr) (matrixRectangleVector P Q X hXl hXr)).val =
        matrixSubmoduleTraceProjection (ℂ ∙ W) X := by
  apply (finiteMatrixHilbertEquiv d).injective
  simp only [LinearEquiv.apply_symm_apply, matrixSubmoduleTraceProjection_embedding,
    Submodule.map_span, Set.image_singleton, Submodule.starProjection_singleton]
  unfold matrixRectangleLineProjection
  rw [Submodule.starProjection_singleton]
  rfl

end MIPStar.Connes.MatrixSupport
