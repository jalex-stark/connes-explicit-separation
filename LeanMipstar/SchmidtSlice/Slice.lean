module

public import Mathlib
public import LeanMipstar.Game.Defs
public import LeanMipstar.Game.Basic
public import LeanMipstar.Spatial.Tensor
public import LeanMipstar.Game.Valid

@[expose] public section
/-!
# Conjugate-linear slices of a bipartite state

The spatial convention in `\label{eq:spatial}` uses a completed Hilbert
tensor product. Construct the two associated maps by Riesz representation.
-/

namespace MIPStar.SchmidtSlice

open UniformSpace Spatial ContinuousLinearMap
open scoped TensorProduct InnerProductSpace ComplexConjugate

noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

abbrev Space (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] := Completion (E ⊗[ℂ] F)

omit [CompleteSpace E] [CompleteSpace F] in
def pureVec (x : E) (y : F) : Space E F := ↑(x ⊗ₜ[ℂ] y)

omit [CompleteSpace E] [CompleteSpace F] in
theorem norm_pure (x : E) (y : F) : ‖pureVec x y‖ = ‖x‖ * ‖y‖ := by
  rw [pureVec, Completion.norm_coe, TensorProduct.norm_tmul]

omit [CompleteSpace E] [CompleteSpace F] in
def insertL (y : F) : E →L[ℂ] Space E F :=
  LinearMap.mkContinuous
    { toFun := fun x => pureVec x y
      map_add' := by intros; simp [pureVec, TensorProduct.add_tmul, Completion.coe_add]
      map_smul' := by intros; simp [pureVec, ← TensorProduct.smul_tmul'] }
    ‖y‖ (fun x => by change ‖pureVec x y‖ ≤ _; rw [norm_pure, mul_comm])

omit [CompleteSpace E] [CompleteSpace F] in
def insertR (x : E) : F →L[ℂ] Space E F :=
  LinearMap.mkContinuous
    { toFun := pureVec x
      map_add' := by intros; simp [pureVec, TensorProduct.tmul_add, Completion.coe_add]
      map_smul' := by intros; simp [pureVec, TensorProduct.tmul_smul] }
    ‖x‖ (fun y => (norm_pure x y).le)

open scoped InnerProductSpace

/-- The slice `D y` characterized by `⟪x,D y⟫ = ⟪x ⊗ y,ψ⟫`. -/
def left (ψ : Space E F) : F →L⋆[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun y => adjoint (insertL y) ψ
      map_add' := by
        intro y z
        apply ext_inner_left ℂ
        intro x
        rw [inner_add_right, adjoint_inner_right, adjoint_inner_right, adjoint_inner_right]
        change ⟪insertR x (y + z), ψ⟫_ℂ = _
        rw [map_add, inner_add_left]
        rfl
      map_smul' := by
        intro r y
        apply ext_inner_left ℂ
        intro x
        rw [inner_smul_right, adjoint_inner_right, adjoint_inner_right]
        change ⟪insertR x (r • y), ψ⟫_ℂ = _
        rw [map_smul, inner_smul_left]
        rfl }
    ‖ψ‖ (by
      intro y
      have ht : ‖insertL (E := E) y‖ ≤ ‖y‖ :=
        opNorm_le_bound _ (norm_nonneg _) (fun x => by
          change ‖pureVec x y‖ ≤ _
          rw [norm_pure, mul_comm])
      refine (le_opNorm (adjoint (insertL y)) ψ).trans ?_
      rw [adjoint.norm_map, mul_comm ‖ψ‖]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _))

/-- The opposite slice `D' x` on the second factor. -/
def right (ψ : Space E F) : E →L⋆[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := fun x => adjoint (insertR x) ψ
      map_add' := by
        intro x z
        apply ext_inner_left ℂ
        intro y
        rw [inner_add_right, adjoint_inner_right, adjoint_inner_right, adjoint_inner_right]
        change ⟪insertL y (x + z), ψ⟫_ℂ = _
        rw [map_add, inner_add_left]
        rfl
      map_smul' := by
        intro r x
        apply ext_inner_left ℂ
        intro y
        rw [inner_smul_right, adjoint_inner_right, adjoint_inner_right]
        change ⟪insertL y (r • x), ψ⟫_ℂ = _
        rw [map_smul, inner_smul_left]
        rfl }
    ‖ψ‖ (by
      intro x
      have ht : ‖insertR (F := F) x‖ ≤ ‖x‖ :=
        opNorm_le_bound _ (norm_nonneg _) (fun y => (norm_pure x y).le)
      refine (le_opNorm (adjoint (insertR x)) ψ).trans ?_
      rw [adjoint.norm_map, mul_comm ‖ψ‖]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _))

variable (ψ : Space E F)

omit [CompleteSpace F] in
theorem left_inner (x : E) (y : F) : ⟪x, left ψ y⟫_ℂ = ⟪pureVec x y, ψ⟫_ℂ :=
  adjoint_inner_right (insertL y) x ψ

omit [CompleteSpace E] in
theorem right_inner (x : E) (y : F) : ⟪y, right ψ x⟫_ℂ = ⟪pureVec x y, ψ⟫_ℂ :=
  adjoint_inner_right (insertR x) y ψ

theorem left_right (x : E) (y : F) : ⟪x, left ψ y⟫_ℂ = ⟪y, right ψ x⟫_ℂ := by
  rw [left_inner, right_inner]

end

end MIPStar.SchmidtSlice
