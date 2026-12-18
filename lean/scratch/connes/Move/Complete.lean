import scratch.connes.Move.Gram
import scratch.connes.AltPort.MatrixProjectionIntermediateRank
import scratch.connes.AltPort.MatrixPolarCompletionDistance

/-! FINITE2.md §7. Complete a polar factor onto a given projection without
assuming equal ranks. The initial support may now use the spare coordinates.
This extends the equal-rank argument in AltPort.MatrixPolarCompletionDistance. -/
namespace MIPStar.Connes.Move

open Matrix AltPort
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {m n : ℕ}

/-- The initial projection can be extended to the exact prescribed rank. -/
theorem extend_initial (X : Matrix (Fin m) (Fin n) ℂ) {E : CMatrix m}
    (he : IsStarProjection E) (hex : E*X = X) (hr : E.rank ≤ n) :
    ∃ Q : CMatrix n, IsStarProjection Q ∧ Q.rank = E.rank ∧ X * Q = X := by
  let V := matrixRectPolar X
  have hi := matrixRectPolar_initial_projection X
  have hf := matrixRectPolar_final_projection X
  have hle := matrixRectPolar_final_le he hex
  have hI : (Vᴴ * V).rank ≤ E.rank := by
    have h := matrixProjection_rank_sub_add he hf hle
    have hv : (Vᴴ*V).rank = (V*Vᴴ).rank := by
      rw [Matrix.rank_conjTranspose_mul_self,Matrix.rank_self_mul_conjTranspose]
    rw [hv]
    exact (Nat.le_add_left _ _).trans_eq h
  have hn : E.rank ≤ (1 : CMatrix n).rank := by simpa using hr
  obtain ⟨Q,hq,hIQ,_,hQr⟩ := exists_matrixProjection_intermediate_rank hi
    (IsStarProjection.one (CMatrix n)) hi.le_one E.rank hI hn
  refine ⟨Q,hq,hQr,?_⟩
  have hv : V * Q = V := by
    have hvi : V * (Vᴴ * V) = V := matrixPartialIsometry_mul_initial hi
    calc
      V * Q = (V * (Vᴴ * V)) * Q := by rw [hvi]
      _ = V := by rw [Matrix.mul_assoc, (projection_le_iff_mul_eq_left hi hq).mp hIQ,hvi]
  have hd : Q * Vᴴ = Vᴴ := by
    simpa only [conjTranspose_mul,hq.isSelfAdjoint.isHermitian.eq] using
      congrArg Matrix.conjTranspose hv
  have hfac : Vᴴ * matrixRectAbs Xᴴ = Xᴴ := by
    rw [show V = matrixRectPolar X from rfl,← matrixRectPolar_conjTranspose,
      matrixRectPolar_mul_abs]
  apply Matrix.conjTranspose_injective
  rw [conjTranspose_mul,hq.isSelfAdjoint.isHermitian.eq,← hfac,← Matrix.mul_assoc,hd]

/-- In the new ambient dimension one loses no more than the squared distance
of the original and prescribed range projections. -/
theorem complete (r : ℕ) {Y : Matrix (Fin m) (Fin n) ℂ}
    (hy : IsStarProjection (Yᴴ * Y)) {E : CMatrix m} (he : IsStarProjection E)
    (hr : E.rank ≤ n) :
    ∃ Z : Matrix (Fin m) (Fin n) ℂ, IsStarProjection (Zᴴ * Z) ∧ Z * Zᴴ = E ∧
      rectHSNorm r (Z-Y)^2 ≤ rectHSNorm r (Y*Yᴴ-E)^2 := by
  have hp := matrixPartialIsometry_final_projection hy
  have heX : E * (E * Y) = E * Y := by rw [← Matrix.mul_assoc,he.isIdempotentElem.eq]
  obtain ⟨Q,hq,hqr,hX⟩ := extend_initial _ he heX hr
  obtain ⟨Z,hzi,hzf,hZX⟩ := exists_matrixPolar_completion hq he hqr hX heX
  have hz : IsStarProjection (Zᴴ * Z) := hzi.symm ▸ hq
  have hEz : E * Z = Z := by
    rw [← hzf,Matrix.mul_assoc,matrixPartialIsometry_mul_initial hz]
  have hzE : Zᴴ * E = Zᴴ := by
    simpa only [conjTranspose_mul,he.isSelfAdjoint.isHermitian.eq] using
      congrArg Matrix.conjTranspose hEz
  have hzy : Zᴴ * Y = matrixRectAbs (E * Y) := by
    rw [← hzE, Matrix.mul_assoc]
    exact hZX
  have ht := matrixTraceReal_mono r (matrixRectAbs_ge_gram_of_gram_le_one
    ((matrixProjection_compression_gram_le he Y).trans hy.le_one))
  rw [matrixProjection_compression_gram he,matrixTraceReal_mul_comm r (Yᴴ * E) Y,
    ← Matrix.mul_assoc] at ht
  refine ⟨Z,hz,hzf,?_⟩
  rw [rectHSNorm_sub_sq,matrixTraceReal_mul_comm r Zᴴ Z,hzf,
    matrixTraceReal_mul_comm r Yᴴ Y,hzy,
    rectHSNorm_sub_sq_hermitian r hp.isSelfAdjoint.isHermitian he.isSelfAdjoint.isHermitian,
    hp.isIdempotentElem.eq,he.isIdempotentElem.eq]
  linarith only [ht]

#print axioms complete

end
end MIPStar.Connes.Move
