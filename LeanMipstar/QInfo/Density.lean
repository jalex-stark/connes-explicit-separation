module

public import Mathlib

@[expose] public section
/-!
# Density matrices

Finite-dimensional density matrices, following Bavarian–Vidick–Yuen, "Anchored parallel
repetition for nonlocal games" (`scratch/refs/bvy/anchoring-arxiv.tex`, Section 2, around
line 487): a density matrix is a positive semidefinite matrix with trace `1`; a pure state
`ψ : ι → ℂ` gives the rank-one density matrix `|ψ⟩⟨ψ| = vecMulVec ψ (star ψ)`; a
classical-quantum state on `X × ι` is `∑ₓ p(x) |x⟩⟨x| ⊗ ρₓ`.

## Main definitions

* `MIPStar.QInfo.IsDensity ρ`: `ρ` is positive semidefinite with trace `1`.
* `MIPStar.QInfo.pureState ψ`: the matrix `|ψ⟩⟨ψ|`.
* `MIPStar.QInfo.ketBra x`: the classical basis projection `|x⟩⟨x|`.
* `MIPStar.QInfo.cqState p ρ`: the classical-quantum state `∑ₓ p x • (|x⟩⟨x| ⊗ₖ ρ x)`.
-/

open Matrix
open scoped Kronecker ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedSimpArgs false

namespace MIPStar.QInfo

variable {ι : Type*} [Fintype ι]

/-- A density matrix: positive semidefinite with trace `1` (BVY, line 487). -/
def IsDensity (ρ : Matrix ι ι ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

lemma IsDensity.posSemidef {ρ : Matrix ι ι ℂ} (h : IsDensity ρ) : ρ.PosSemidef := h.1

lemma IsDensity.trace_eq {ρ : Matrix ι ι ℂ} (h : IsDensity ρ) : ρ.trace = 1 := h.2

lemma IsDensity.isHermitian {ρ : Matrix ι ι ℂ} (h : IsDensity ρ) : ρ.IsHermitian := h.1.1

/-- The rank-one matrix `|ψ⟩⟨ψ|` of a vector `ψ`. When `ψ` is a unit vector this is the density
matrix BVY denote by `ψ` (line 489). -/
def pureState (ψ : ι → ℂ) : Matrix ι ι ℂ := vecMulVec ψ (star ψ)

lemma pureState_apply (ψ : ι → ℂ) (i j : ι) : pureState ψ i j = ψ i * star (ψ j) := rfl

lemma pureState_posSemidef (ψ : ι → ℂ) : (pureState ψ).PosSemidef :=
  posSemidef_vecMulVec_self_star ψ

lemma trace_pureState (ψ : ι → ℂ) : (pureState ψ).trace = star ψ ⬝ᵥ ψ := by
  rw [pureState, trace_vecMulVec, dotProduct_comm]

/-- The pure state of a unit vector is a density matrix. -/
theorem isDensity_pureState {ψ : ι → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) : IsDensity (pureState ψ) :=
  ⟨pureState_posSemidef ψ, by rw [trace_pureState, hψ]⟩

lemma pureState_mul_pureState (ψ φ : ι → ℂ) :
    pureState ψ * pureState φ = (star ψ ⬝ᵥ φ) • vecMulVec ψ (star φ) := by
  ext i j
  simp only [pureState, vecMulVec_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma conjTranspose_pureState (ψ : ι → ℂ) : (pureState ψ)ᴴ = pureState ψ :=
  (pureState_posSemidef ψ).1

/-- A convex combination of density matrices is a density matrix. -/
theorem IsDensity.sum {X : Type*} {s : Finset X} {p : X → ℝ} {ρ : X → Matrix ι ι ℂ}
    (hp : ∀ x ∈ s, 0 ≤ p x) (hp1 : ∑ x ∈ s, p x = 1) (hρ : ∀ x ∈ s, IsDensity (ρ x)) :
    IsDensity (∑ x ∈ s, (p x : ℂ) • ρ x) := by
  refine ⟨posSemidef_sum s fun x hx => (hρ x hx).1.smul ?_, ?_⟩
  · exact_mod_cast hp x hx
  · rw [trace_sum]
    simp only [trace_smul, smul_eq_mul]
    rw [Finset.sum_congr rfl fun x hx => by rw [(hρ x hx).2, mul_one]]
    exact_mod_cast hp1

/-- A convex combination of two density matrices is a density matrix. -/
theorem IsDensity.convex {ρ σ : Matrix ι ι ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : IsDensity ((t : ℂ) • ρ + ((1 - t : ℝ) : ℂ) • σ) := by
  refine ⟨(hρ.1.smul ?_).add (hσ.1.smul ?_), ?_⟩
  · exact_mod_cast ht0
  · exact_mod_cast sub_nonneg.2 ht1
  · rw [trace_add, trace_smul, trace_smul, hρ.2, hσ.2]; push_cast; simp

section ketBra

variable [DecidableEq ι]

/-- The classical basis projection `|x⟩⟨x|`. -/
def ketBra (x : ι) : Matrix ι ι ℂ := single x x 1

lemma ketBra_eq_pureState (x : ι) : ketBra x = pureState (Pi.single x 1) := by
  ext i j
  simp only [ketBra, single_apply, pureState_apply, Pi.single_apply]
  by_cases hi : i = x <;> by_cases hj : j = x <;> simp [hi, hj, eq_comm, Ne.symm]

lemma ketBra_posSemidef (x : ι) : (ketBra x).PosSemidef := by
  rw [ketBra_eq_pureState]; exact pureState_posSemidef _

lemma trace_ketBra (x : ι) : (ketBra x).trace = 1 := by
  simp [ketBra, trace_single_eq_same]

end ketBra

/-- The classical-quantum state `ρ^{XE} = ∑ₓ p(x) |x⟩⟨x|^X ⊗ ρₓ^E` (BVY, line 487). -/
noncomputable def cqState {X : Type*} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (ρ : X → Matrix ι ι ℂ) : Matrix (X × ι) (X × ι) ℂ :=
  ∑ x, (p x : ℂ) • (ketBra x ⊗ₖ ρ x)

lemma cqState_apply {X : Type*} [Fintype X] [DecidableEq X] (p : X → ℝ)
    (ρ : X → Matrix ι ι ℂ) (x y : X) (i j : ι) :
    cqState p ρ (x, i) (y, j) = if x = y then (p x : ℂ) * ρ x i j else 0 := by
  simp only [cqState, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, ketBra, single_apply,
    smul_eq_mul]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b = x
    · subst hb; simp [h]
    · simp [hb]

/-- A classical-quantum state built from a probability distribution and density matrices is a
density matrix. -/
theorem isDensity_cqState {X : Type*} [Fintype X] [DecidableEq X] {p : X → ℝ}
    {ρ : X → Matrix ι ι ℂ} (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hρ : ∀ x, IsDensity (ρ x)) : IsDensity (cqState p ρ) :=
  IsDensity.sum (fun x _ => hp x) hp1 fun x _ =>
    ⟨(ketBra_posSemidef x).kronecker (hρ x).1, by
      rw [trace_kronecker, trace_ketBra, (hρ x).2, one_mul]⟩

end MIPStar.QInfo
