module

public import Support.ProjectionOrder

/-! # Projection frames and partial isometries -/

@[expose] public section

namespace MIPStar.Connes.MatrixKit
open Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrixPartialIsometry_mul_initial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W : Matrix ι κ ℂ} (hW : IsStarProjection (Wᴴ * W)) : W * (Wᴴ * W) = W := by
  have he : W * (1 - Wᴴ * W) = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW.mul_one_sub_self,
      Matrix.mul_zero]
  rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, eq_comm] at he

theorem matrixPartialIsometry_final_projection {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W : Matrix ι κ ℂ} (hW : IsStarProjection (Wᴴ * W)) : IsStarProjection (W * Wᴴ) := by
  refine isStarProjection_iff'.mpr ⟨?_, ?_⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc W Wᴴ, matrixPartialIsometry_mul_initial hW]
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

noncomputable def matrixProjectionFrame {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    Matrix ι {i // hP.isSelfAdjoint.isHermitian.eigenvalues i ≠ 0} ℂ :=
  fun r c => (hP.isSelfAdjoint.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) r c.1

theorem matrixProjectionFrame_initial {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    (matrixProjectionFrame hP)ᴴ * matrixProjectionFrame hP = 1 := by
  let U := hP.isSelfAdjoint.isHermitian.eigenvectorUnitary
  let e : {i // hP.isSelfAdjoint.isHermitian.eigenvalues i ≠ 0} → ι := Subtype.val
  change (U.val.submatrix id e)ᴴ * (U.val.submatrix id e) = _
  have hu : U.valᴴ * U.val = 1 := U.property.1
  rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    hu, Matrix.submatrix_one e Subtype.val_injective]

/-- The chosen columns lie in the range. -/
theorem matrixProjectionFrame_fixed {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    P * matrixProjectionFrame hP = matrixProjectionFrame hP := by
  let h := hP.isSelfAdjoint.isHermitian
  ext i j
  have he : h.eigenvalues j.val = 1 := (matrixProjection_eigenvalues_mem hP j.val).resolve_left j.2
  have hf := h.mulVec_eigenvectorBasis j.val
  rw [he, one_smul] at hf
  exact congrFun hf i

theorem matrixProjectionFrame_final {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    matrixProjectionFrame hP * (matrixProjectionFrame hP)ᴴ = P := by
  let F := matrixProjectionFrame hP
  have hF : Fᴴ * F = 1 := matrixProjectionFrame_initial hP
  have hFF : IsStarProjection (F * Fᴴ) :=
    matrixPartialIsometry_final_projection (hW := by rw [hF]; exact .one _)
  apply matrixProjection_eq_of_le_rank_eq hFF hP
  · rw [projection_le_iff_mul_eq_right hFF hP, ← Matrix.mul_assoc, matrixProjectionFrame_fixed hP]
  · rw [Matrix.rank_self_mul_conjTranspose, ← Matrix.rank_conjTranspose_mul_self F, hF,
      Matrix.rank_one, hP.isSelfAdjoint.isHermitian.rank_eq_card_non_zero_eigs]

theorem exists_matrixPartialIsometry_of_rank_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Matrix κ κ ℂ} {Q : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hrank : P.rank = Q.rank) :
    ∃ W : Matrix ι κ ℂ, Wᴴ * W = P ∧ W * Wᴴ = Q := by
  let I := {i // hP.isSelfAdjoint.isHermitian.eigenvalues i ≠ 0}
  let J := {i // hQ.isSelfAdjoint.isHermitian.eigenvalues i ≠ 0}
  have hc : Fintype.card I = Fintype.card J :=
    hP.isSelfAdjoint.isHermitian.rank_eq_card_non_zero_eigs.symm.trans
      (hrank.trans hQ.isSelfAdjoint.isHermitian.rank_eq_card_non_zero_eigs)
  let e : I ≃ J := Fintype.equivOfCardEq hc
  let F := matrixProjectionFrame hP
  let G := (matrixProjectionFrame hQ).submatrix id e
  have hG : Gᴴ * G = 1 := by
    unfold G
    rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      matrixProjectionFrame_initial, Matrix.submatrix_one_equiv]
  have hg : G * Gᴴ = Q := by
    unfold G
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, matrixProjectionFrame_final]
    rfl
  refine ⟨G * Fᴴ, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Gᴴ, hG, Matrix.one_mul, matrixProjectionFrame_final]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Fᴴ, matrixProjectionFrame_initial, Matrix.one_mul, hg]

theorem rectHSNorm_mul_sq_le_of_final_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq κ]
    (r : Nat) (A : Matrix ν κ ℂ) {B : Matrix κ ι ℂ} (hB : B * Bᴴ ≤ 1) :
    rectHSNorm r (A * B) ^ 2 ≤ rectHSNorm r A ^ 2 := by
  classical
  have h := matrixTraceReal_nonneg r
    ((Matrix.le_iff.mp hB).mul_mul_conjTranspose_same A).nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, matrixTraceReal_sub,
    matrixTraceReal_finalGram, ← Matrix.mul_assoc, Matrix.mul_assoc (A * B),
    ← Matrix.conjTranspose_mul, matrixTraceReal_finalGram] at h
  exact sub_nonneg.mp h

theorem rectHSNorm_mul_sq_le_of_partialIsometry {κ ν : Type*} [Fintype κ] [Fintype ν]
    [DecidableEq κ] (r : Nat) (A : Matrix ν κ ℂ) {B : Matrix κ ι ℂ}
    (hB : IsStarProjection (Bᴴ * B)) : rectHSNorm r (A * B) ^ 2 ≤ rectHSNorm r A ^ 2 :=
  rectHSNorm_mul_sq_le_of_final_le_one r A (matrixPartialIsometry_final_projection hB).le_one

theorem rectHSNorm_frame_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq κ]
    (r : Nat) {F : Matrix ι κ ℂ} (hF : Fᴴ * F = 1) (X : Matrix κ ν ℂ) :
    rectHSNorm r (F * X) = rectHSNorm r X := by
  simp only [rectHSNorm_eq_sqrt_gram]
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ, hF, Matrix.one_mul]

theorem rectHSNorm_mul_frame_adjoint {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq κ]
    (r : Nat) {F : Matrix ι κ ℂ} (hF : Fᴴ * F = 1) (X : Matrix ν κ ℂ) :
    rectHSNorm r (X * Fᴴ) = rectHSNorm r X := by
  rw [← rectHSNorm_conjTranspose r (X * Fᴴ), Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, rectHSNorm_frame_mul _ hF, rectHSNorm_conjTranspose]

theorem exists_matrixCornerUnitary {κ : Type*} [Fintype κ] [DecidableEq κ]
    {q : Matrix ι ι ℂ} (hq : IsStarProjection q) {F : Matrix ι κ ℂ}
    (hFi : Fᴴ * F = 1) (hFf : F * Fᴴ = q) {W : Matrix ι ι ℂ}
    (hWi : Wᴴ * W = q) (hWf : W * Wᴴ = q) :
    ∃ v : Matrix.unitaryGroup κ ℂ, F * v.val * Fᴴ = W := by
  have hw : W * q = W := by
    rw [← hWi]
    exact matrixPartialIsometry_mul_initial (by rw [hWi]; exact hq)
  have hw' : q * W = W := by rw [← hWf, Matrix.mul_assoc, hWi, hw]
  have hf : q * F = F := by rw [← hFf, Matrix.mul_assoc, hFi, Matrix.mul_one]
  let V := Fᴴ * (W * F)
  have hV : Vᴴ * V = 1 := by
    unfold V
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc F, hFf, ← Matrix.mul_assoc q, hw',
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hWi, hf, hFi]
  refine ⟨⟨V, Matrix.mem_unitaryGroup_iff'.mpr hV⟩, ?_⟩
  change F * (Fᴴ * (W * F)) * Fᴴ = W
  rw [← Matrix.mul_assoc F, hFf, ← Matrix.mul_assoc q, hw', Matrix.mul_assoc, hFf, hw]

/-- Multiplication on the right by a subprojection restricts the initial
space of a partial isometry. -/
private theorem restrict_initial {W P p : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hp : IsStarProjection p) (hW : Wᴴ * W = P) (hpP : p ≤ P) :
    (W * p)ᴴ * (W * p) = p := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW,
    (projection_le_iff_mul_eq_right hp hP).mp hpP, show pᴴ = p from hp.isSelfAdjoint.star_eq,
    hp.isIdempotentElem.eq]

omit [DecidableEq ι] in
private theorem restrict_final {W p : Matrix ι ι ℂ} (hp : IsStarProjection p) :
    W * p * Wᴴ = (W * p) * (W * p)ᴴ := by
  rw [Matrix.conjTranspose_mul, show pᴴ = p from hp.isSelfAdjoint.star_eq,
    ← Matrix.mul_assoc, Matrix.mul_assoc W p p, hp.isIdempotentElem.eq]

theorem matrixPartialIsometry_transport_projection {W P p : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hp : IsStarProjection p) (hW : Wᴴ * W = P) (hpP : p ≤ P) :
    IsStarProjection (W * p * Wᴴ) := by
  rw [restrict_final hp]
  exact matrixPartialIsometry_final_projection (by rw [restrict_initial hP hp hW hpP]; exact hp)

theorem matrixTraceReal_partialIsometry_transport (r : Nat) {W P p : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hp : IsStarProjection p) (hW : Wᴴ * W = P) (hpP : p ≤ P) :
    matrixTraceReal r (W * p * Wᴴ) = matrixTraceReal r p := by
  rw [restrict_final hp, matrixTraceReal_mul_comm, restrict_initial hP hp hW hpP]

theorem matrixPartialIsometry_transport_rank {W P p : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hp : IsStarProjection p) (hW : Wᴴ * W = P) (hpP : p ≤ P) :
    (W * p * Wᴴ).rank = p.rank := by
  rw [restrict_final hp, Matrix.rank_self_mul_conjTranspose, ← Matrix.rank_conjTranspose_mul_self,
    restrict_initial hP hp hW hpP]

theorem matrixProjection_conjugate_le_gram {p : Matrix ι ι ℂ}
    (hp : IsStarProjection p) (W : Matrix ι ι ℂ) : W * p * Wᴴ ≤ W * Wᴴ := by
  simpa only [mul_one] using star_right_conjugate_le_conjugate hp.le_one W

end MIPStar.Connes.MatrixKit
