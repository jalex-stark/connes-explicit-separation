module

public import Mathlib

@[expose] public section
/-!
# Operators on the Hilbert tensor product

For the spatial correlations of Ji–Natarajan–Vidick–Wright–Yuen (`eq:spatial`) we use the
completion of the algebraic tensor product in its inner product norm. We prove boundedness
before extending the tensor product of two local operators to the completion.
-/

namespace MIPStar.Spatial

open UniformSpace
open scoped TensorProduct InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A finite expansion of a state in local coordinates for `eq:spatial`. -/
noncomputable def ket {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι → E) (f : κ → F)
    (ψ : ι × κ → ℂ) : E ⊗[ℂ] F :=
  ∑ i, ψ i • (e i.1 ⊗ₜ[ℂ] f i.2)

/-- Every algebraic tensor has an expansion in two finite orthonormal families. This is
the finite-support step in the approximation of `eq:spatial`. -/
theorem exists_expansion (z : E ⊗[ℂ] F) :
    ∃ (m n : ℕ) (e : Fin m → E) (f : Fin n → F) (ψ : Fin m × Fin n → ℂ),
      Orthonormal ℂ e ∧ Orthonormal ℂ f ∧ z = ket e f ψ := by
  obtain ⟨U, V, _, _, hz⟩ :=
    TensorProduct.exists_finite_submodule_of_setFinite {z} (Set.finite_singleton z)
  obtain ⟨w, rfl⟩ := Set.singleton_subset_iff.mp hz
  let e := stdOrthonormalBasis ℂ U
  let f := stdOrthonormalBasis ℂ V
  let b := e.tensorProduct f
  refine ⟨_, _, _, _, (b.repr w).ofLp, e.orthonormal.comp_linearIsometry U.subtypeₗᵢ,
    f.orthonormal.comp_linearIsometry V.subtypeₗᵢ, ?_⟩
  conv_lhs => rw [← b.sum_repr w]
  simp only [ket, b, map_sum, map_smul, OrthonormalBasis.tensorProduct_apply',
    TensorProduct.mapIncl, TensorProduct.map_tmul]
  rfl

private theorem norm_sum_tmul_sq {ι : Type} [Fintype ι] (v : ι → E) {f : ι → F}
    (hf : Orthonormal ℂ f) :
    ‖∑ i, v i ⊗ₜ[ℂ] f i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  classical
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  simp only [sum_inner, inner_sum, TensorProduct.inner_tmul, orthonormal_iff_ite.mp hf,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [RCLike.re_to_complex, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq (𝕜 := ℂ) (v i)

private theorem norm_map_left_le (A : E →L[ℂ] E) (z : E ⊗[ℂ] F) :
    ‖TensorProduct.map A.toLinearMap LinearMap.id z‖ ≤ ‖A‖ * ‖z‖ := by
  obtain ⟨m, n, e, f, ψ, _, hf, rfl⟩ := exists_expansion z
  let v (j : Fin n) := ∑ i : Fin m, ψ (i, j) • e i
  have hv : ket e f ψ = ∑ j, v j ⊗ₜ[ℂ] f j := by
    simp only [ket, v, Fintype.sum_prod_type_right, TensorProduct.sum_tmul,
      TensorProduct.smul_tmul']
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hv, map_sum, mul_pow, norm_sum_tmul_sq v hf]
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  rw [norm_sum_tmul_sq _ hf, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (v i)) _

/-- The product norm bound on the algebraic tensor product for the operators in
`eq:spatial`. No finite-dimensionality assumption on the local spaces is needed. -/
theorem norm_map_le (A : E →L[ℂ] E) (B : F →L[ℂ] F) (z : E ⊗[ℂ] F) :
    ‖TensorProduct.map A.toLinearMap B.toLinearMap z‖ ≤ ‖A‖ * ‖B‖ * ‖z‖ := by
  have hb := norm_map_left_le B (TensorProduct.comm ℂ E F z)
  rw [TensorProduct.map_comm, TensorProduct.norm_comm, TensorProduct.norm_comm] at hb
  have ha := norm_map_left_le A (TensorProduct.map LinearMap.id B.toLinearMap z)
  rw [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp] at ha
  rw [mul_assoc]
  exact ha.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

/-- The operator `A ⊗ B` of `eq:spatial` on the completed Hilbert tensor product. -/
noncomputable def tensorOp (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    Completion (E ⊗[ℂ] F) →L[ℂ] Completion (E ⊗[ℂ] F) :=
  ((TensorProduct.map A.toLinearMap B.toLinearMap).mkContinuous
    (‖A‖ * ‖B‖) (norm_map_le A B)).completion

/-- On the dense algebraic subspace, the completed operator of `eq:spatial` acts by
the algebraic tensor product. -/
theorem tensorOp_coe (A : E →L[ℂ] E) (B : F →L[ℂ] F) (z : E ⊗[ℂ] F) :
    tensorOp A B (z : Completion (E ⊗[ℂ] F)) =
      (TensorProduct.map A.toLinearMap B.toLinearMap z : E ⊗[ℂ] F) := by
  rw [tensorOp, ContinuousLinearMap.completion_apply_coe]
  rfl

/-- The product bound still holds after completion in `eq:spatial`. -/
theorem norm_tensorOp_le (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    ‖tensorOp A B‖ ≤ ‖A‖ * ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  induction z using Completion.induction_on with
  | hp => exact isClosed_le (tensorOp A B).continuous.norm (continuous_const.mul continuous_norm)
  | ih z =>
    rw [tensorOp_coe, Completion.norm_coe, Completion.norm_coe]
    exact norm_map_le A B z

end MIPStar.Spatial
