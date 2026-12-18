module

public import Support.Operator

/-! # Block columns and block unitaries -/

@[expose] public section

namespace MIPStar.Connes.MatrixKit
open Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

def matrixBlockColumn {κ : μ → Type*} (A : ∀ i, Matrix (κ i) ι ℂ) : Matrix (Σ i, κ i) ι ℂ :=
  fun p j => A p.1 p.2 j

theorem matrixBlockColumn_gram
    {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
    {κ : μ → Type*} [∀ i, Fintype (κ i)]
    (A : ∀ i, Matrix (κ i) ι ℂ) :
    (matrixBlockColumn A)ᴴ * matrixBlockColumn A = ∑ i, (A i)ᴴ * A i := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_sigma, Matrix.conjTranspose_apply,
    matrixBlockColumn]

noncomputable def matrixBlockLabel {κ : μ → Type*} [∀ i, DecidableEq (κ i)] (i : μ) :
    Matrix (Σ j, κ j) (Σ j, κ j) ℂ :=
  Matrix.diagonal (fun p => if p.1 = i then (1 : ℂ) else 0)

/-- Left multiplication by a block label keeps exactly the rows of that block. -/
private theorem label_apply {κ : μ → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (i : μ) (X : Matrix (Σ j, κ j) (Σ j, κ j) ℂ) (r c : Σ j, κ j) :
    (matrixBlockLabel (κ := κ) i * X) r c = if r.1 = i then X r c else 0 := by
  rw [matrixBlockLabel, Matrix.diagonal_mul]
  split <;> simp

theorem matrixBlockLabel_projection {κ : μ → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (i : μ) : IsStarProjection (matrixBlockLabel (κ := κ) i) := by
  apply isStarProjection_iff'.mpr
  constructor
  · ext p q
    rw [label_apply]
    by_cases h : p.1 = i <;> simp [matrixBlockLabel, Matrix.diagonal_apply, h]
  · rw [Matrix.star_eq_conjTranspose, matrixBlockLabel, Matrix.diagonal_conjTranspose]
    congr 1
    funext p
    by_cases h : p.1 = i <;> simp [h]

theorem matrixBlockLabel_orthogonal {κ : μ → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {i j : μ} (hij : i ≠ j) :
    matrixBlockLabel (κ := κ) i * matrixBlockLabel (κ := κ) j = 0 := by
  ext p q
  rw [label_apply]
  by_cases h : p.1 = i <;> simp [h, matrixBlockLabel, Matrix.diagonal_apply, hij]

theorem matrixBlockLabel_sum {κ : μ → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] :
    ∑ i, matrixBlockLabel (κ := κ) i = 1 := by
  ext p q
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases h : p = q <;> simp [matrixBlockLabel, h]

noncomputable def matrixBlockUnitary {κ : μ → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (V : ∀ i, Matrix.unitaryGroup (κ i) ℂ) : Matrix.unitaryGroup (Σ i, κ i) ℂ := by
  let M : Matrix (Σ i, κ i) (Σ i, κ i) ℂ := fun p q =>
    if h : p.1 = q.1 then (V p.1).val p.2 (h ▸ q.2) else 0
  refine ⟨M, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  have hm : M = Matrix.blockDiagonal' (fun i ↦ (V i).val) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases h : i = j
    · subst j
      rw [Matrix.blockDiagonal'_apply_eq]
      simp [M]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
      simp [M, h]
  rw [hm, Matrix.star_eq_conjTranspose, Matrix.blockDiagonal'_conjTranspose,
    ← Matrix.blockDiagonal'_mul]
  have h (i : μ) : (V i).valᴴ * (V i).val = 1 := (V i).property.1
  simp only [h]
  exact Matrix.blockDiagonal'_one

variable {κ : μ → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

omit [Fintype ι] [DecidableEq ι] in
/-- Blockwise action on a column of rectangular matrices. -/
theorem matrixBlockUnitary_mul_column (V : ∀ i, Matrix.unitaryGroup (κ i) ℂ)
    (A : ∀ i, Matrix (κ i) ι ℂ) :
    (matrixBlockUnitary V).val * matrixBlockColumn A =
      matrixBlockColumn (fun i ↦ (V i).val * A i) := by
  ext ⟨i, a⟩ j
  rw [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single i]
  · simp [matrixBlockUnitary, matrixBlockColumn, Matrix.mul_apply]
  · intro k hk
    simp [matrixBlockUnitary, hk.symm]

theorem rectHSNorm_blockColumn_intertwiner_sq (r : ℕ) (U : Matrix.unitaryGroup ι ℂ)
    (V : ∀ i, Matrix.unitaryGroup (κ i) ℂ) (A : ∀ i, Matrix (κ i) ι ℂ) :
    rectHSNorm r ((matrixBlockUnitary V).val * matrixBlockColumn A - matrixBlockColumn A * U.val) ^ 2 =
      ∑ i, rectHSNorm r ((V i).val * A i - A i * U.val) ^ 2 := by
  rw [matrixBlockUnitary_mul_column]
  let D (i : μ) := (V i).val * A i - A i * U.val
  change rectHSNorm r (matrixBlockColumn D) ^ 2 = ∑ i, rectHSNorm r (D i) ^ 2
  simp only [← matrixTraceReal_gram, matrixBlockColumn_gram, matrixTraceReal_sum]

end MIPStar.Connes.MatrixKit
