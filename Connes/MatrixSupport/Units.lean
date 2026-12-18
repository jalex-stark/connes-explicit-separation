module

public import Connes.MatrixSupport.Rectangles

/-!
# Projections onto a span of supported matrix entries

These lemmas provide the matrix-unit interface used by ShortBand and ShortPad.
The statement names come from the Gao–Yu–Zhi formalization. We test orthogonality
against the generators of a span, without assuming linear independence or even
nonvanishing of the individual entries.
-/

@[expose] public section
namespace MIPStar.Connes.MatrixSupport

open AltPort Finset
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

variable {d : ℕ} {μ : Type*}

theorem matrixUnitSpan_unit_mem (W : μ → μ → CMatrix d) (i j : μ) :
    W i j ∈ matrixUnitSpan W :=
  MatrixKit.matrixUnitSpan_mem_basis W i j

section Supported
variable (E : μ → CMatrix d) (W : μ → μ → CMatrix d)
  (hE : ∀ i, IsStarProjection (E i)) (horth : Pairwise (fun i j => E i * E j = 0))
  (hsupport : ∀ i j, E i * W i j = W i j ∧ W i j * E j = W i j)

include horth hsupport in
private theorem other_left (i j k : μ) (h : k ≠ i) : E k * W i j = 0 := by
  conv_lhs => rhs; rw [← (hsupport i j).1]
  rw [← mul_assoc, horth h, zero_mul]

include horth hsupport in
private theorem other_right (i j l : μ) (h : l ≠ j) : W i j * E l = 0 := by
  conv_lhs => lhs; rw [← (hsupport i j).2]
  rw [mul_assoc, horth h.symm, mul_zero]

include horth hsupport in
theorem matrixUnitSpan_le_rectangle_sum [Fintype μ] :
    matrixUnitSpan W ≤ matrixRectangleSubmodule (∑ i, E i) (∑ i, E i) := by
  classical
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  change (∑ k, E k) * W i j = W i j ∧ W i j * (∑ k, E k) = W i j
  rw [sum_mul, mul_sum, sum_eq_single_of_mem i (mem_univ i)
    (fun k _ h => other_left E W horth hsupport i j k h),
    sum_eq_single_of_mem j (mem_univ j) (fun l _ h => other_right E W horth hsupport i j l h)]
  exact hsupport i j

variable [NeZero d]

private theorem test_span (X Z : CMatrix d) (hz : Z ∈ matrixUnitSpan W)
    (pair : ∀ i j, normalizedTrace (star (X-Z) * W i j) = 0) :
    matrixSubmoduleTraceProjection (matrixUnitSpan W) X = Z := by
  let e := finiteMatrixHilbertEquiv d
  apply e.injective
  rw [matrixSubmoduleTraceProjection_embedding]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · exact ⟨Z, hz, rfl⟩
  rintro _ ⟨Y,hY,rfl⟩
  change inner ℂ (e X - e Z) (e Y) = 0
  rw [← map_sub]
  unfold MatrixKit.matrixUnitSpan at hY
  induction hY using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨i,j⟩,rfl⟩ := hy
    exact (finiteMatrixHilbert_inner d _ _).trans (pair i j)
  | zero => rw [map_zero, inner_zero_right]
  | add x y _ _ hx hy => rw [map_add, inner_add_right, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, inner_smul_right, hx, mul_zero]

include hE horth hsupport in
theorem matrixUnitSpan_projection_compression [Fintype μ] (X : CMatrix d) :
    matrixSubmoduleTraceProjection (matrixUnitSpan W) ((∑ i, E i) * X * (∑ i, E i)) =
      matrixSubmoduleTraceProjection (matrixUnitSpan W) X := by
  rw [← sub_eq_zero, ← map_sub]
  refine test_span W _ 0 (Submodule.zero_mem _) fun i j => ?_
  have h := matrixUnitSpan_le_rectangle_sum E W horth hsupport
    (matrixUnitSpan_unit_mem W i j)
  have hp := matrixProjection_sum E hE horth
  rw [sub_zero, star_sub, sub_mul, normalizedTrace_sub,
    matrixRectangle_pairing_compress_left _ _ _ _ hp hp h.1 h.2, sub_self]

omit [NeZero d] in
include hsupport in
private theorem line_le (i j : μ) :
    (ℂ ∙ W i j) ≤ matrixRectangleSubmodule (E i) (E j) :=
  (Submodule.span_singleton_le_iff_mem _ _).mpr (hsupport i j)

include hE horth hsupport in
theorem matrixUnitSpan_projection_rectangle (i j : μ) (X : CMatrix d)
    (hXl : E i * X = X) (hXr : X * E j = X) :
    matrixSubmoduleTraceProjection (matrixUnitSpan W) X =
      matrixSubmoduleTraceProjection (ℂ ∙ W i j) X := by
  let L := ℂ ∙ W i j
  let Z := matrixSubmoduleTraceProjection L X
  have hz : Z ∈ L := matrixSubmoduleTraceProjection_mem L X
  have hR : X - Z ∈ matrixRectangleSubmodule (E i) (E j) :=
    Submodule.sub_mem _ ⟨hXl,hXr⟩ (line_le E W hsupport i j hz)
  have same : normalizedTrace (star (X-Z) * W i j) = 0 := by
    rw [← finiteMatrixHilbert_inner d, map_sub, matrixSubmoduleTraceProjection_embedding]
    exact Submodule.starProjection_inner_eq_zero _ _ ⟨W i j, Submodule.mem_span_singleton_self _, rfl⟩
  refine test_span W X Z (((Submodule.span_singleton_le_iff_mem _ _).mpr
    (matrixUnitSpan_unit_mem W i j)) hz) fun k l => ?_
  by_cases hk : k = i
  · subst k
    by_cases hl : l = j
    · subst l; exact same
    rw [← matrixRectangle_pairing_compress_left (E i) (E l) _ _ (hE i) (hE l)
      (hsupport i l).1 (hsupport i l).2, hR.1]
    have he : (X-Z) * E l = 0 := by
      conv_lhs => lhs; rw [← hR.2]
      rw [mul_assoc, horth (Ne.symm hl), mul_zero]
    rw [he, star_zero, zero_mul, normalizedTrace_zero]
  rw [← matrixRectangle_pairing_compress_left (E k) (E l) _ _ (hE k) (hE l)
    (hsupport k l).1 (hsupport k l).2]
  have he : E k * (X-Z) = 0 := by
    conv_lhs => rhs; rw [← hR.1]
    rw [← mul_assoc, horth hk, zero_mul]
  rw [he, zero_mul, star_zero, zero_mul, normalizedTrace_zero]

include hE horth hsupport in
theorem matrixUnitSpan_projection_invariant (i j : μ) :
    ∀ X ∈ matrixRectangleSubmodule (E i) (E j),
      matrixSubmoduleTraceProjection (matrixUnitSpan W) X ∈ matrixRectangleSubmodule (E i) (E j) := by
  intro X hX
  rw [matrixUnitSpan_projection_rectangle E W hE horth hsupport i j X hX.1 hX.2]
  exact line_le E W hsupport i j (matrixSubmoduleTraceProjection_mem _ _)

end Supported

section Completion
variable [Fintype μ] [DecidableEq μ] (o : μ → μ) (W : μ → μ → CMatrix d)
  (hzero : ∀ i j, o i ≠ o j → W i j = 0)
  (hmul : ∀ i j k l, o i = o j → W i j * W k l = if j = k then W i l else 0)
  (hstar : ∀ i j, star (W i j) = W j i)

include hzero hmul in
theorem matrixUnitSpan_diagonal_identity {X : CMatrix d} (hX : X ∈ matrixUnitSpan W) :
    (∑ i, W i i) * X = X ∧ X * (∑ i, W i i) = X := by
  suffices sub : matrixUnitSpan W ≤ matrixRectangleSubmodule (∑ i, W i i) (∑ i, W i i) from
    sub hX
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  change (∑ k, W k k) * W i j = W i j ∧ W i j * (∑ k, W k k) = W i j
  by_cases h : o i = o j
  · simp [sum_mul, mul_sum, fun k => hmul k k i j rfl, fun k => hmul i j k k h]
  · simp [hzero i j h]

include hmul hstar in
theorem matrixUnitSpan_diagonal_projection : IsStarProjection (∑ i, W i i) :=
  (MatrixKit.matrixUnitSpan_sum_diag_proj o W hmul hstar).1

theorem mem_matrixUnitCompletionAlgebra_iff (X : CMatrix d) :
    X ∈ matrixUnitCompletionAlgebra o W hzero hmul hstar ↔
      ∃ A ∈ matrixUnitSpan W, ∃ B : CMatrix d,
        ((1 - ∑ i, W i i) * B = B ∧ B * (1 - ∑ i, W i i) = B) ∧ A + B = X := by
  let R := 1 - ∑ i, W i i
  have hh : R * R = R :=
    (matrixUnitSpan_diagonal_projection o W hmul hstar).one_sub.isIdempotentElem.eq
  change (∃ A ∈ matrixUnitSpan W, ∃ Y, X = A + R * Y * R) ↔ _
  constructor
  · rintro ⟨A,hA,Y,rfl⟩
    refine ⟨A,hA,R*Y*R,⟨?_,?_⟩,rfl⟩
    · rw [← mul_assoc, ← mul_assoc, hh]
    · rw [mul_assoc, hh]
  · rintro ⟨A,hA,B,⟨hl,hr⟩,rfl⟩
    exact ⟨A,hA,B,by rw [hl,hr]⟩

theorem matrixUnitCompletionAlgebra_unit_mem (i j : μ) :
    W i j ∈ matrixUnitCompletionAlgebra o W hzero hmul hstar :=
  ⟨W i j, matrixUnitSpan_unit_mem W i j, 0, by simp⟩

end Completion
end MIPStar.Connes.MatrixSupport
