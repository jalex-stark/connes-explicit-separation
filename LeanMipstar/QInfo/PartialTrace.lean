module

public import LeanMipstar.QInfo.Density

@[expose] public section
/-!
# Partial traces

For a matrix `ρ` on `ιA × ιB`, `traceB ρ` (BVY's `ρ^A`) traces out the second factor and
`traceA ρ` (BVY's `ρ^B`) traces out the first.

## Main results

* `traceB_kronecker`, `traceA_kronecker`: behaviour on `A ⊗ₖ B`.
* `trace_traceB`, `trace_traceA`: the trace is preserved.
* `PosSemidef.traceB`, `PosSemidef.traceA`, `IsDensity.traceB`, `IsDensity.traceA`.
* `trace_kronecker_one_mul`, `trace_one_kronecker_mul`: `Tr((M ⊗ 1) ρ) = Tr(M ρ^A)`.
* `traceB_pureState`, `traceA_pureState`: reduced states of a pure state in terms of the
  coefficient matrix `Ψ i j = ψ (i, j)`.
* `traceB_traceB`, `traceA_traceA`, `traceA_traceB_assoc`: three systems.
-/

open Matrix
open scoped Kronecker ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedSimpArgs false

noncomputable section

namespace MIPStar.QInfo

variable {ιA ιB ιC : Type*} [Fintype ιA] [Fintype ιB] [Fintype ιC]

/-- Partial trace over the second factor: `(tr_B ρ) i j = ∑ b, ρ (i, b) (j, b)`. -/
def traceB (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) : Matrix ιA ιA ℂ :=
  Matrix.of fun i j => ∑ b, ρ (i, b) (j, b)

/-- Partial trace over the first factor: `(tr_A ρ) i j = ∑ a, ρ (a, i) (a, j)`. -/
def traceA (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) : Matrix ιB ιB ℂ :=
  Matrix.of fun i j => ∑ a, ρ (a, i) (a, j)

lemma traceB_apply (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) (i j : ιA) :
    traceB ρ i j = ∑ b, ρ (i, b) (j, b) := rfl

lemma traceA_apply (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) (i j : ιB) :
    traceA ρ i j = ∑ a, ρ (a, i) (a, j) := rfl

/-- The partial trace over `B` as a linear map. -/
def traceBₗ : Matrix (ιA × ιB) (ιA × ιB) ℂ →ₗ[ℂ] Matrix ιA ιA ℂ where
  toFun := traceB
  map_add' ρ σ := by ext i j; simp [traceB_apply, Finset.sum_add_distrib]
  map_smul' c ρ := by ext i j; simp [traceB_apply, Finset.mul_sum]

/-- The partial trace over `A` as a linear map. -/
def traceAₗ : Matrix (ιA × ιB) (ιA × ιB) ℂ →ₗ[ℂ] Matrix ιB ιB ℂ where
  toFun := traceA
  map_add' ρ σ := by ext i j; simp [traceA_apply, Finset.sum_add_distrib]
  map_smul' c ρ := by ext i j; simp [traceA_apply, Finset.mul_sum]

@[simp] lemma traceBₗ_apply (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) : traceBₗ ρ = traceB ρ := rfl
@[simp] lemma traceAₗ_apply (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) : traceAₗ ρ = traceA ρ := rfl

lemma traceB_add (ρ σ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceB (ρ + σ) = traceB ρ + traceB σ := traceBₗ.map_add ρ σ
lemma traceA_add (ρ σ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceA (ρ + σ) = traceA ρ + traceA σ := traceAₗ.map_add ρ σ
lemma traceB_sub (ρ σ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceB (ρ - σ) = traceB ρ - traceB σ := traceBₗ.map_sub ρ σ
lemma traceA_sub (ρ σ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceA (ρ - σ) = traceA ρ - traceA σ := traceAₗ.map_sub ρ σ
lemma traceB_smul (c : ℂ) (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceB (c • ρ) = c • traceB ρ := traceBₗ.map_smul c ρ
lemma traceA_smul (c : ℂ) (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceA (c • ρ) = c • traceA ρ := traceAₗ.map_smul c ρ
lemma traceB_sum {X : Type*} (s : Finset X) (ρ : X → Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceB (∑ x ∈ s, ρ x) = ∑ x ∈ s, traceB (ρ x) := map_sum traceBₗ ρ s
lemma traceA_sum {X : Type*} (s : Finset X) (ρ : X → Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceA (∑ x ∈ s, ρ x) = ∑ x ∈ s, traceA (ρ x) := map_sum traceAₗ ρ s

/-- The partial trace over `B` preserves the trace. -/
theorem trace_traceB (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) : (traceB ρ).trace = ρ.trace := by
  simp only [trace, diag, traceB_apply, Fintype.sum_prod_type]

/-- The partial trace over `A` preserves the trace. -/
theorem trace_traceA (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) : (traceA ρ).trace = ρ.trace := by
  simp only [trace, diag, traceA_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- `tr_B (A ⊗ B) = Tr(B) • A`. -/
theorem traceB_kronecker (A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ) :
    traceB (A ⊗ₖ B) = B.trace • A := by
  ext i j
  simp [traceB_apply, kroneckerMap_apply, trace, ← Finset.mul_sum, mul_comm]

/-- `tr_A (A ⊗ B) = Tr(A) • B`. -/
theorem traceA_kronecker (A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ) :
    traceA (A ⊗ₖ B) = A.trace • B := by
  ext i j
  simp [traceA_apply, kroneckerMap_apply, trace, ← Finset.sum_mul]

lemma conjTranspose_traceB (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    (traceB ρ)ᴴ = traceB ρᴴ := by
  ext i j; simp [traceB_apply, conjTranspose_apply]

lemma conjTranspose_traceA (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    (traceA ρ)ᴴ = traceA ρᴴ := by
  ext i j; simp [traceA_apply, conjTranspose_apply]

/-- The isometry `|a⟩ ↦ |a⟩ ⊗ |b⟩` used to write `tr_B ρ = ∑_b V_bᴴ ρ V_b`. -/
def embB [DecidableEq ιA] [DecidableEq ιB] (b : ιB) : Matrix (ιA × ιB) ιA ℂ :=
  Matrix.of fun p a => if p = (a, b) then 1 else 0

/-- The isometry `|b⟩ ↦ |a⟩ ⊗ |b⟩` used to write `tr_A ρ = ∑_a W_aᴴ ρ W_a`. -/
def embA [DecidableEq ιA] [DecidableEq ιB] (a : ιA) : Matrix (ιA × ιB) ιB ℂ :=
  Matrix.of fun p b => if p = (a, b) then 1 else 0

lemma traceB_eq_sum [DecidableEq ιA] [DecidableEq ιB] (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceB ρ = ∑ b : ιB, (embB (ιA := ιA) b).conjTranspose * ρ * embB b := by
  ext i j
  simp only [traceB_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  change ρ (i, b) (j, b) = ∑ q,
    (∑ p, star (if p = (i, b) then (1 : ℂ) else 0) * ρ p q) *
      (if q = (j, b) then (1 : ℂ) else 0)
  rw [Finset.sum_eq_single (j, b) (fun p _ hp => by simp [hp]) (by simp)]
  rw [Finset.sum_eq_single (i, b) (fun p _ hp => by simp [hp]) (by simp)]
  simp

lemma traceA_eq_sum [DecidableEq ιA] [DecidableEq ιB] (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceA ρ = ∑ a : ιA, (embA (ιB := ιB) a).conjTranspose * ρ * embA a := by
  ext i j
  simp only [traceA_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  change ρ (a, i) (a, j) = ∑ q,
    (∑ p, star (if p = (a, i) then (1 : ℂ) else 0) * ρ p q) *
      (if q = (a, j) then (1 : ℂ) else 0)
  rw [Finset.sum_eq_single (a, j) (fun p _ hp => by simp [hp]) (by simp)]
  rw [Finset.sum_eq_single (a, i) (fun p _ hp => by simp [hp]) (by simp)]
  simp

/-- The partial trace over `B` preserves positive semidefiniteness. -/
theorem PosSemidef.traceB {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ} (h : ρ.PosSemidef) :
    (QInfo.traceB ρ).PosSemidef := by
  classical
  rw [traceB_eq_sum]
  exact posSemidef_sum _ fun b _ => h.conjTranspose_mul_mul_same _

/-- The partial trace over `A` preserves positive semidefiniteness. -/
theorem PosSemidef.traceA {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ} (h : ρ.PosSemidef) :
    (QInfo.traceA ρ).PosSemidef := by
  classical
  rw [traceA_eq_sum]
  exact posSemidef_sum _ fun a _ => h.conjTranspose_mul_mul_same _

/-- The reduced state `ρ^A` of a density matrix is a density matrix. -/
theorem IsDensity.traceB {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ} (h : IsDensity ρ) :
    IsDensity (QInfo.traceB ρ) := ⟨PosSemidef.traceB h.1, by rw [trace_traceB, h.2]⟩

/-- The reduced state `ρ^B` of a density matrix is a density matrix. -/
theorem IsDensity.traceA {ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ} (h : IsDensity ρ) :
    IsDensity (QInfo.traceA ρ) := ⟨PosSemidef.traceA h.1, by rw [trace_traceA, h.2]⟩

lemma traceB_kronecker_one_mul [DecidableEq ιB] (M : Matrix ιA ιA ℂ)
    (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceB ((M ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρ) = M * traceB ρ := by
  ext i j
  simp only [traceB_apply, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single b (fun b' _ hb => by simp [hb, Ne.symm hb]) (by simp)]
  simp

lemma traceB_mul_kronecker_one [DecidableEq ιB] (M : Matrix ιA ιA ℂ)
    (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceB (ρ * (M ⊗ₖ (1 : Matrix ιB ιB ℂ))) = traceB ρ * M := by
  ext i j
  simp only [traceB_apply, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single b (fun b' _ hb => by simp [hb, Ne.symm hb]) (by simp)]
  simp

lemma traceA_one_kronecker_mul [DecidableEq ιA] (M : Matrix ιB ιB ℂ)
    (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceA (((1 : Matrix ιA ιA ℂ) ⊗ₖ M) * ρ) = M * traceA ρ := by
  ext i j
  simp only [traceA_apply, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Finset.mul_sum]
  calc _ = ∑ a, ∑ b', M i b' * ρ (a, b') (a, j) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        simp
    _ = _ := Finset.sum_comm

/-- Duality of the partial trace: `Tr((M ⊗ 1) ρ) = Tr(M ρ^A)`. -/
theorem trace_kronecker_one_mul [DecidableEq ιB] (M : Matrix ιA ιA ℂ)
    (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    ((M ⊗ₖ (1 : Matrix ιB ιB ℂ)) * ρ).trace = (M * traceB ρ).trace := by
  rw [← trace_traceB, traceB_kronecker_one_mul]

/-- Duality of the partial trace: `Tr((1 ⊗ M) ρ) = Tr(M ρ^B)`. -/
theorem trace_one_kronecker_mul [DecidableEq ιA] (M : Matrix ιB ιB ℂ)
    (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    (((1 : Matrix ιA ιA ℂ) ⊗ₖ M) * ρ).trace = (M * traceA ρ).trace := by
  rw [← trace_traceA, traceA_one_kronecker_mul]

/-! ### Pure states -/

/-- The coefficient matrix `Ψ i j = ψ (i, j)` of a bipartite vector. -/
def coeffMatrix (ψ : ιA × ιB → ℂ) : Matrix ιA ιB ℂ := Matrix.of fun i j => ψ (i, j)

/-- The reduced state on `A` of a pure state: `tr_B |ψ⟩⟨ψ| = Ψ Ψᴴ`. -/
theorem traceB_pureState (ψ : ιA × ιB → ℂ) :
    traceB (pureState ψ) = coeffMatrix ψ * (coeffMatrix ψ)ᴴ := by
  ext i j; simp [traceB_apply, pureState_apply, coeffMatrix, Matrix.mul_apply]

/-- The reduced state on `B` of a pure state: `tr_A |ψ⟩⟨ψ| = Ψᵀ (Ψᵀ)ᴴ`. -/
theorem traceA_pureState (ψ : ιA × ιB → ℂ) :
    traceA (pureState ψ) = (coeffMatrix ψ)ᵀ * ((coeffMatrix ψ)ᵀ)ᴴ := by
  ext i j; simp [traceA_apply, pureState_apply, coeffMatrix, Matrix.mul_apply]

/-! ### Three systems -/

/-- Tracing out `C` and then `B` from `(A × B) × C` equals tracing out `B × C` at once. -/
theorem traceB_traceB (ρ : Matrix ((ιA × ιB) × ιC) ((ιA × ιB) × ιC) ℂ) :
    traceB (traceB ρ) =
      traceB (reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC) ρ) := by
  ext i j
  simp [traceB_apply, Fintype.sum_prod_type]

/-- Tracing out `A` and then `B` from `A × (B × C)` equals tracing out `A × B` at once. -/
theorem traceA_traceA (ρ : Matrix (ιA × (ιB × ιC)) (ιA × (ιB × ιC)) ℂ) :
    traceA (traceA ρ) =
      traceA (reindex (Equiv.prodAssoc ιA ιB ιC).symm (Equiv.prodAssoc ιA ιB ιC).symm ρ) := by
  ext i j
  simp only [traceA_apply, reindex_apply, Equiv.symm_symm, of_apply, Fintype.sum_prod_type,
    submatrix_apply, Equiv.prodAssoc_apply]
  exact Finset.sum_comm

/-- On `(A × B) × C`, tracing out `C` then `A` equals tracing out `A` (of `A × (B × C)`)
then `C`: both give the reduced state on `B`. -/
theorem traceA_traceB_assoc (ρ : Matrix ((ιA × ιB) × ιC) ((ιA × ιB) × ιC) ℂ) :
    traceA (traceB ρ) =
      traceB (traceA (reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC) ρ)) := by
  ext i j
  simp only [traceA_apply, traceB_apply, reindex_apply, of_apply, submatrix_apply,
    Equiv.prodAssoc_symm_apply]
  exact Finset.sum_comm

end MIPStar.QInfo

end
