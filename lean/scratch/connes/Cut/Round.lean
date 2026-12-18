import scratch.connes.Cut.Common
import scratch.connes.Cut.Telescope
import scratch.connes.AltPort.MatrixCornerUnitary
import scratch.connes.AltPort.MatrixProjectionSubrank

/-! SQUARES §4. Polar compression of every generator to one projection range,
transport of every row through its rectangular orthonormal frame, and the
change from Frobenius norm to normalized Hilbert–Schmidt norm on that range. -/

namespace MIPStar.Connes.Cut

open Crown AltPort Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d n : ℕ} {P : CMatrix d}

/-- Frobenius mass of a projection is the actual dimension of its range. -/
theorem mass_eq_rank (hP : IsStarProjection P) :
    rectHSNorm 1 P ^ 2 = (P.rank : ℝ) := by
  rw [← matrixTraceReal_gram, hP.isSelfAdjoint.isHermitian.eq, hP.isIdempotentElem.eq,
    matrixTraceReal_projection_rank 1 hP, Nat.cast_one, div_one]

theorem rank_ne_zero (hP : IsStarProjection P) (hne : P ≠ 0) : NeZero P.rank := by
  refine ⟨fun he => ?_⟩
  have hm := mass_eq_rank hP
  rw [he, Nat.cast_zero] at hm
  exact hne ((rectHSNorm_eq_zero_iff (by decide : 0 < 1) P).mp (eq_zero_of_pow_eq_zero hm))

/-- The same frame works for all 27 polar completions. -/
theorem rounded_names (hP : IsStarProjection P) (u : Fin 27 → UnitaryMatrix d) :
    ∃ F : Matrix (Fin d) (Fin P.rank) ℂ, Fᴴ * F = 1 ∧ F * Fᴴ = P ∧
      ∃ v : Fin 27 → UnitaryMatrix P.rank, ∀ j, Cross F (u j) (v j) (boundary u P j) := by
  have hi : IsStarProjection (1 : CMatrix P.rank) := IsStarProjection.one (R := CMatrix P.rank)
  have hr : (1 : CMatrix P.rank).rank = P.rank := by rw [rank_one, Fintype.card_fin]
  obtain ⟨F, hFi, hFf⟩ := exists_matrixPartialIsometry_of_rank_eq hi hP hr
  refine ⟨F, hFi, hFf, ?_⟩
  have aux (j : Fin 27) :
      ∃ v : UnitaryMatrix P.rank, Cross F (u j) v (boundary u P j) := by
    obtain ⟨v, _, hv⟩ := exists_matrixFrameCompressionUnitary 1 hP hFi hFf (u j)
    refine ⟨v, ?_⟩
    unfold Cross boundary
    rw [rectHSNorm_sub_comm 1 (P * (u j).val)]
    exact (sq_le_sq₀ (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _)).mp hv
  exact ⟨fun j => (aux j).choose, fun j => (aux j).choose_spec⟩

/-- The residual and the letter errors are charged jointly before normalization. -/
theorem rounded_word {F : Matrix (Fin d) (Fin n) ℂ}
    (hFi : Fᴴ * F = 1) (hFf : F * Fᴴ = P)
    {u : Fin 27 → UnitaryMatrix d} {v : Fin 27 → UnitaryMatrix n}
    (h : ∀ j, Cross F (u j) (v j) (boundary u P j)) (i : Fin 41) :
    rectHSNorm 1 (residual v i) ^ 2 ≤ 17/4 * budget u (residual u) P := by
  have e := cross_residual h i
  rw [rectHSNorm_frame_mul 1 hFi, ← rectHSNorm_mul_frame_adjoint 1 hFi (residual u i * F),
    Matrix.mul_assoc, hFf] at e
  refine (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) e 2).trans ?_
  exact (fee_with_residual _ i _).trans
    (mul_le_mul_of_nonneg_left (budget_row u (residual u) P i) (by norm_num))

/-- Divide the squared error by the nonzero rank. -/
theorem normalize_bound [NeZero n] {θ : ℝ} (hθ : 0 ≤ θ) {X : CMatrix n}
    (h : rectHSNorm 1 X ^ 2 ≤ 17/4 * (135 * θ * (n : ℝ))) :
    hsNorm X ≤ 24 * Real.sqrt θ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have e : hsNorm X ^ 2 * (n : ℝ) = rectHSNorm 1 X ^ 2 := by
    rw [← rectHSNorm_eq_hsNorm, rectHSNorm_sq, rectHSNorm_sq, Nat.cast_one,
      div_one, div_mul_cancel₀ _ hn.ne']
  apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
  apply (mul_le_mul_iff_left₀ hn).mp
  rw [e, mul_pow, Real.sq_sqrt hθ]
  linarith only [h, mul_nonneg hθ hn.le]

/-- The selected corner supports one assignment for all 41 signed equations. -/
theorem round_program {θ : ℝ} (hθ : 0 ≤ θ) (hP : IsStarProjection P) (hne : P ≠ 0)
    (u : Fin 27 → UnitaryMatrix d)
    (hcost : budget u (residual u) P ≤ 135 * θ * rectHSNorm 1 P ^ 2) :
    ∃ v : Fin 27 → UnitaryMatrix P.rank, Program (24 * Real.sqrt θ) v := by
  letI := rank_ne_zero hP hne
  obtain ⟨F, hFi, hFf, v, h⟩ := rounded_names hP u
  rw [mass_eq_rank hP] at hcost
  refine ⟨v, fun i => ?_⟩
  change hsNorm (residual v i) ≤ _
  exact normalize_bound hθ ((rounded_word hFi hFf h i).trans
    (mul_le_mul_of_nonneg_left hcost (by norm_num)))

#print axioms rounded_names
#print axioms rounded_word
#print axioms normalize_bound
#print axioms round_program

end MIPStar.Connes.Cut
