module

public import GaoYuZhi.MatrixKit.Basic
public import GaoYuZhi.MatrixKit.Markov
public import Support.ProjectionColumn
public import Support.ProjectionDistance
public import Support.ProjectionExpectation
public import Support.ProjectionFamilies
public import Support.ProjectionPinching
public import Support.ProjectionPositive

/-! # Projection estimates and block structure -/

@[expose] public section

namespace MIPStar.Connes.MatrixKit
open Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

/-- The rectangular norm identity comes from `Support.ProjectionColumn`.
This adapter sums it using the analysis interface's Markov weights. -/
theorem matrixIntertwiningEnergy_blockColumn {h : Nat} {κ : μ → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (r : Nat) (U : Fin h → Matrix.unitaryGroup ι ℂ)
    (V : Fin h → ∀ i, Matrix.unitaryGroup (κ i) ℂ) (A : ∀ i, Matrix (κ i) ι ℂ) :
    matrixIntertwiningEnergy r U (fun j => matrixBlockUnitary (V j)) (matrixBlockColumn A) =
      ∑ i, matrixIntertwiningEnergy r U (fun j => V j i) (A i) := by
  simp only [matrixIntertwiningEnergy, rectHSNorm_blockColumn_intertwiner_sq, ← Finset.mul_sum]
  rw [Finset.sum_comm]

end MIPStar.Connes.MatrixKit

namespace MIPStar.Connes.AltPort
export MIPStar.Connes.MatrixKit (
  projection_le_iff_mul_eq_right projection_le_iff_mul_eq_left
  matrixProjection_eigenvalues_mem matrix_rank_eq_nonzero_eigenvalue_card
  matrix_rank_eq_nonzero_eigenvalue_sum matrixTraceReal_projection_rank
  matrixProjection_trace_eq_rank matrixProjection_rank_trace_mono matrixProjection_trace_re_pos
  matrixSubprojection_rank_le matrixProjection_rank_sub_add matrixProjection_eq_of_le_rank_eq
  matrixProjection_subprojections_orthogonal matrixProjection_sum matrixProjection_sum_rank
  matrixBasisProjection matrixBasisProjection_isStarProjection matrixBasisProjection_rank
  exists_matrixProjection_intermediate_rank
  matrixRealSupport matrixRealInv matrixRealSupport_isStarProjection matrixRealInv_isSelfAdjoint
  matrixRealSupport_mul mul_matrixRealSupport matrixRealInv_mul mul_matrixRealInv
  matrixRealInv_mul_support matrixRealSupport_projection matrixRealSupport_le_projection
  matrixProjectionFrame matrixProjectionFrame_initial matrixProjectionFrame_final
  matrixPartialIsometry_mul_initial matrixPartialIsometry_final_projection
  exists_matrixPartialIsometry_of_rank_eq
  rectHSNorm_mul_sq_le_of_final_le_one rectHSNorm_mul_sq_le_of_partialIsometry
  rectHSNorm_frame_mul rectHSNorm_mul_frame_adjoint exists_matrixCornerUnitary
  matrixPartialIsometry_transport_projection matrixTraceReal_partialIsometry_transport
  matrixPartialIsometry_transport_rank matrixProjection_conjugate_le_gram
  hsNorm_sub_sq_selfAdjoint hsNorm_projection_sq matrixProjection_diagonal_bounds
  normalizedTrace_diagonal_mul_real hsNorm_diagonal_sub_projection_sq
  matrixProjection_trace_difference_le matrixProjection_compression_hsNorm_le
  matrixProjection_compression_trace_bound matrixProjection_compression_loss
  matrixProjection_compression_bounds matrixCorner_mass_le_scalar_error
  matrixProjectionCompletion matrixProjectionCompletion_none matrixProjectionCompletion_some
  matrixProjectionCompletion_isStarProjection matrixProjectionCompletion_orthogonal
  matrixProjectionCompletion_sum matrixOrthogonalSum_complement_orthogonal
  exists_matrixMaximalOrthogonalFamily exists_matrixProjection_excluding_two
  matrixRetainedBlockProjection matrixRetainedBlockProjection_isStarProjection
  matrixRetainedBlockProjection_trace matrixRetainedBlockProjection_sum
  matrixSubprojection_sum_trace_loss
  matrix_posPart_eq_cfc matrix_one_sub_posPart_cfc normalizedTrace_posPart_variational
  normalizedTrace_posPart_add_le normalizedTrace_posPart_sum_le
  matrixTraceSubmodule matrixTraceProjection matrixTraceProjection_embedding
  matrixTraceProjection_mem matrixTraceProjection_eq_self matrixTraceProjection_hsNorm_le
  matrixTraceProjection_orthogonal matrixTraceProjection_unique matrixTraceProjection_star
  matrixTraceProjection_nonneg matrixTraceProjection_matrixOpNorm_le
  matrixBlockPinch matrixBlockPinch_idempotent matrixBlockPinch_trace_pairing
  matrixUnitary_compression_gram_le rectHSNorm_unitary_bad_corner_le
  rectHSNorm_unitary_pinching_defect_sum rectHSNorm_unitary_pinching_commutator_sum
  matrixCorner_cross_mul matrixCorner_gram_support matrixCorner_sum_block_left
  matrixCorner_sum_block_right matrixCorner_sum_gram matrixCorner_sum_mem_unitary
  rectHSNorm_orthogonal_sum_sq matrixContraction_gram_le_support
  matrixOrthogonalRectangles_sum_contraction matrixOrthogonalRectangles_sum_hsNorm_sq
  matrixBlockColumn matrixBlockColumn_gram matrixBlockLabel matrixBlockLabel_projection
  matrixBlockLabel_orthogonal matrixBlockLabel_sum matrixBlockUnitary
  matrixIntertwiningEnergy_blockColumn
)
end MIPStar.Connes.AltPort
