/- MatrixKit: derived from Gao-Yu-Zhi, explicit-linear-system-game-formalization,
   https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization
   commit 714041680d5a7125d0f475d63241e433fce65713.  Rewritten against Mathlib by
   an AI agent with their files in view; many lines coincide with theirs.  Not
   independent work.  See third_party/gao-yu-zhi/README.md. -/
module

public import GaoYuZhi.MatrixKit.Basic
public import GaoYuZhi.MatrixKit.Markov
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# MatrixKit.Projections

Mathlib-native proofs for finite-dimensional matrix star projections:
Loewner order characterization, eigenvalues, rank-trace identities, intermediate-rank
projections, spectral support and pseudoinverse, frames and partial isometries,
orthogonal completion/exclusion/retained blocks, positive-part trace variational
formula, conditional expectation (trace projection onto a star subalgebra),
block pinching, unitary pinching energy, orthogonal corner/rectangle sums, and
block columns.
-/

@[expose] public section

namespace MIPStar.Connes.MatrixKit

open Finset
open scoped BigOperators Matrix MatrixOrder ComplexOrder

/-! ## Star Projection Order, Eigenvalues, Rank, & Trace -/

section ProjOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem projection_le_iff_mul_eq_right {P Q : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) : P ≤ Q ↔ Q * P = P := by
  constructor
  · intro hle
    have h0 : 0 ≤ (1 - Q) * P * (1 - Q) := by
      have h := star_left_conjugate_nonneg hP.nonneg (1 - Q)
      rwa [hQ.one_sub.isSelfAdjoint.star_eq] at h
    have h1 : (1 - Q) * P * (1 - Q) ≤ (1 - Q) * Q * (1 - Q) := by
      have h := star_left_conjugate_le_conjugate hle (1 - Q)
      rwa [hQ.one_sub.isSelfAdjoint.star_eq] at h
    have hzero : (1 - Q) * Q = 0 := by rw [sub_mul, one_mul, hQ.isIdempotentElem.eq, sub_self]
    rw [hzero, zero_mul] at h1
    have hconj0 : (1 - Q) * P * (1 - Q) = 0 := le_antisymm h1 h0
    have hgram : ((1 - Q) * P)ᴴ * ((1 - Q) * P) = 0 := by
      have htr : matrixTraceReal 1 (((1 - Q) * P)ᴴ * ((1 - Q) * P)) = 0 := by
        rw [matrixTraceReal_mul_comm, Matrix.conjTranspose_mul, hP.isSelfAdjoint.isHermitian.eq,
          hQ.one_sub.isSelfAdjoint.isHermitian.eq, Matrix.mul_assoc,
          ← Matrix.mul_assoc P P, hP.isIdempotentElem.eq, ← Matrix.mul_assoc, hconj0,
          matrixTraceReal_zero]
      rw [matrixTraceReal_gram] at htr
      have h0n : rectHSNorm 1 ((1 - Q) * P) = 0 := sq_eq_zero_iff.mp htr
      have h0m : (1 - Q) * P = 0 := (rectHSNorm_eq_zero_iff Nat.one_pos _).mp h0n
      rw [h0m, Matrix.conjTranspose_zero, zero_mul]
    have hprod0 : (1 - Q) * P = 0 := by
      have htr : rectHSNorm 1 ((1 - Q) * P) ^ 2 = 0 := by
        rw [← matrixTraceReal_gram, hgram, matrixTraceReal_zero]
      exact (rectHSNorm_eq_zero_iff Nat.one_pos _).mp (sq_eq_zero_iff.mp htr)
    rw [sub_mul, one_mul, sub_eq_zero] at hprod0
    exact hprod0.symm
  · intro hQP
    have hPQ : P * Q = P := by
      have := congrArg star hQP
      rwa [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] at this
    have hdiff : IsStarProjection (Q - P) := by
      refine ⟨?_, hQ.isSelfAdjoint.sub hP.isSelfAdjoint⟩
      show (Q - P) * (Q - P) = Q - P
      rw [sub_mul, mul_sub, mul_sub, hQ.isIdempotentElem.eq, hP.isIdempotentElem.eq, hQP, hPQ]
      abel
    exact sub_nonneg.mp hdiff.nonneg

theorem projection_le_iff_mul_eq_left {P Q : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) : P ≤ Q ↔ P * Q = P := by
  rw [projection_le_iff_mul_eq_right hP hQ]
  constructor <;> intro h <;>
    have := congrArg star h <;>
    rwa [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] at this

theorem matrixProjection_eigenvalues_mem {P : Matrix ι ι ℂ} (hP : IsStarProjection P) (i : ι) :
    hP.isSelfAdjoint.isHermitian.eigenvalues i = 0 ∨
    hP.isSelfAdjoint.isHermitian.eigenvalues i = 1 := by
  have hH := hP.isSelfAdjoint.isHermitian
  have hv := hH.mulVec_eigenvectorBasis i
  have h2 : P *ᵥ (P *ᵥ hH.eigenvectorBasis i) = (hH.eigenvalues i * hH.eigenvalues i) • ⇑(hH.eigenvectorBasis i) := by
    rw [hv, Matrix.mulVec_smul, hv, smul_smul]
  have h1 : P *ᵥ (P *ᵥ hH.eigenvectorBasis i) = hH.eigenvalues i • ⇑(hH.eigenvectorBasis i) := by
    rw [Matrix.mulVec_mulVec, hP.isIdempotentElem.eq, hv]
  have hne : (⇑(hH.eigenvectorBasis i) : ι → ℂ) ≠ 0 := by
    intro hz
    have hnorm := hH.eigenvectorBasis.orthonormal.1 i
    have : ‖hH.eigenvectorBasis i‖ = 0 := by
      rw [EuclideanSpace.norm_eq]; simp [hz]
    linarith
  have heq : (hH.eigenvalues i * hH.eigenvalues i - hH.eigenvalues i) • ⇑(hH.eigenvectorBasis i) = 0 := by
    rw [sub_smul, ← h2, h1, sub_self]
  have hreal : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by
    have hsc := (smul_eq_zero.mp heq).resolve_right hne
    linarith
  rcases mul_eq_zero.mp hreal with h0 | h1'
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1')

theorem matrix_rank_eq_nonzero_eigenvalue_card {A : Matrix ι ι ℂ} (hA : Matrix.IsHermitian A) :
    A.rank = (univ.filter (fun i => hA.eigenvalues i ≠ 0)).card := by
  have hspec := hA.spectral_theorem
  have hrank : A.rank = (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).rank := by
    conv_lhs => rw [hspec]
    rw [Unitary.conjStarAlgAut_apply]
    have hmul1 : ∀ (X : Matrix ι ι ℂ) (V : Matrix.unitaryGroup ι ℂ), (V.val * X).rank = X.rank := by
      intro X V
      apply le_antisymm (Matrix.rank_mul_le_right _ _)
      have := Matrix.rank_mul_le_right (star V.val) (V.val * X)
      rwa [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul] at this
    have hmul2 : ∀ (X : Matrix ι ι ℂ) (V : Matrix.unitaryGroup ι ℂ), (X * V.val).rank = X.rank := by
      intro X V
      apply le_antisymm (Matrix.rank_mul_le_left _ _)
      have := Matrix.rank_mul_le_left (X * V.val) (star V.val)
      rwa [Matrix.mul_assoc, V.prop.2, Matrix.mul_one] at this
    rw [show (star (hA.eigenvectorUnitary : Matrix ι ι ℂ)) = (hA.eigenvectorUnitary⁻¹ : Matrix.unitaryGroup ι ℂ).val from rfl,
      hmul2 _ (hA.eigenvectorUnitary⁻¹), hmul1 _ hA.eigenvectorUnitary]
    rfl
  rw [hrank, Matrix.rank_diagonal]
  simp [Fintype.card_subtype]

theorem matrix_rank_eq_nonzero_eigenvalue_sum {A : Matrix ι ι ℂ} (hA : Matrix.IsHermitian A) :
    (A.rank : ℝ) = ∑ i, if hA.eigenvalues i = 0 then (0 : ℝ) else 1 := by
  rw [matrix_rank_eq_nonzero_eigenvalue_card hA]
  simp [Finset.sum_ite, Finset.filter_not]

theorem matrixTraceReal_projection_rank (r : Nat) {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    matrixTraceReal r P = (P.rank : ℝ) / (r : ℝ) := by
  have hH := hP.isSelfAdjoint.isHermitian
  rw [matrixTraceReal, matrix_rank_eq_nonzero_eigenvalue_sum hH]
  congr 1
  rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rcases matrixProjection_eigenvalues_mem hP i with h0 | h1
  · simp [h0]
  · simp [h1]

theorem matrixProjection_trace_eq_rank {d : Nat} {P : CMatrix d} (hP : IsStarProjection P) :
    (normalizedTrace P).re = (P.rank : ℝ) / (d : ℝ) := by
  simpa [normalizedTrace_re, matrixTraceReal] using matrixTraceReal_projection_rank d hP

theorem matrixProjection_rank_trace_mono {d : Nat} {P Q : CMatrix d}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hrank : P.rank ≤ Q.rank) :
    (normalizedTrace P).re ≤ (normalizedTrace Q).re := by
  rw [matrixProjection_trace_eq_rank hP, matrixProjection_trace_eq_rank hQ]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hrank) (Nat.cast_nonneg d)

theorem matrixProjection_trace_re_pos {d : Nat} [NeZero d] {P : CMatrix d}
    (hP : IsStarProjection P) (hne : P ≠ 0) : 0 < (normalizedTrace P).re := by
  have hsq : hsNorm P ^ 2 = (normalizedTrace P).re := by
    have := congrArg Complex.re (normalizedTrace_gram P)
    rw [hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq, Complex.ofReal_re] at this
    exact this.symm
  have hpos : 0 < hsNorm P := lt_of_le_of_ne (hsNorm_nonneg P) (Ne.symm (by simpa using hne))
  nlinarith

theorem matrixSubprojection_rank_le {d : Nat} {P Q : CMatrix d}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P ≤ Q) : P.rank ≤ Q.rank := by
  have hQP := (projection_le_iff_mul_eq_right hP hQ).mp hPQ
  rw [← hQP]
  exact Matrix.rank_mul_le_left Q P

theorem matrixProjection_rank_sub_add {P Q : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hle : Q ≤ P) :
    (P - Q).rank + Q.rank = P.rank := by
  have hPQ := (projection_le_iff_mul_eq_right hQ hP).mp hle
  have hQP := (projection_le_iff_mul_eq_left hQ hP).mp hle
  have hsub : IsStarProjection (P - Q) := by
    refine ⟨?_, hP.isSelfAdjoint.sub hQ.isSelfAdjoint⟩
    show (P - Q) * (P - Q) = P - Q
    rw [sub_mul, mul_sub, mul_sub, hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq, hPQ, hQP]; abel
  have h1 := matrixTraceReal_projection_rank 1 hsub
  have h2 := matrixTraceReal_projection_rank 1 hQ
  have h3 := matrixTraceReal_projection_rank 1 hP
  simp only [Nat.cast_one, div_one, matrixTraceReal_sub] at h1 h2 h3
  have hr : ((P - Q).rank : ℝ) + (Q.rank : ℝ) = (P.rank : ℝ) := by linarith
  exact_mod_cast hr

theorem matrixProjection_eq_of_le_rank_eq {P Q : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P ≤ Q) (hr : P.rank = Q.rank) :
    P = Q := by
  have hsub_rank : (Q - P).rank = 0 := by
    have := matrixProjection_rank_sub_add hQ hP hPQ
    omega
  have hQP := (projection_le_iff_mul_eq_right hP hQ).mp hPQ
  have hPQ' := (projection_le_iff_mul_eq_left hP hQ).mp hPQ
  have hsub : IsStarProjection (Q - P) := by
    refine ⟨?_, hQ.isSelfAdjoint.sub hP.isSelfAdjoint⟩
    show (Q - P) * (Q - P) = Q - P
    rw [sub_mul, mul_sub, mul_sub, hQ.isIdempotentElem.eq, hP.isIdempotentElem.eq, hQP, hPQ']; abel
  have hsq : rectHSNorm 1 (Q - P) ^ 2 = 0 := by
    rw [← matrixTraceReal_gram, hsub.isSelfAdjoint.isHermitian.eq, hsub.isIdempotentElem.eq,
      matrixTraceReal_projection_rank 1 hsub, hsub_rank]
    simp
  have hz : Q - P = 0 := (rectHSNorm_eq_zero_iff Nat.one_pos _).mp (sq_eq_zero_iff.mp hsq)
  exact (sub_eq_zero.mp hz).symm

theorem matrixProjection_subprojections_orthogonal {P Q E F : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hE : IsStarProjection E) (hF : IsStarProjection F)
    (hPE : P ≤ E) (hQF : Q ≤ F) (hEF : E * F = 0) : P * Q = 0 := by
  rw [← (projection_le_iff_mul_eq_left hP hE).mp hPE,
    ← (projection_le_iff_mul_eq_right hQ hF).mp hQF,
    Matrix.mul_assoc, ← Matrix.mul_assoc E F, hEF, zero_mul, mul_zero]

theorem matrixProjection_sum {μ : Type*} [Fintype μ] (P : μ → Matrix ι ι ℂ)
    (hP : ∀ i, IsStarProjection (P i)) (horth : Pairwise (fun i j => P i * P j = 0)) :
    IsStarProjection (∑ i, P i) := by
  classical
  refine ⟨?_, ?_⟩
  · show (∑ i, P i) * (∑ j, P j) = ∑ i, P i
    rw [Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact (hP i).isIdempotentElem.eq
    · intro j _ hji; exact horth hji.symm
    · intro hi; exact absurd (mem_univ i) hi
  · show star (∑ i, P i) = ∑ i, P i
    rw [star_sum]
    exact sum_congr rfl fun i _ => (hP i).isSelfAdjoint.star_eq

theorem matrixProjection_sum_rank {μ : Type*} [Fintype μ] (P : μ → Matrix ι ι ℂ)
    (hP : ∀ i, IsStarProjection (P i)) (horth : Pairwise (fun i j => P i * P j = 0)) :
    (∑ i, P i).rank = ∑ i, (P i).rank := by
  have hsum := matrixProjection_sum P hP horth
  have h1 := matrixTraceReal_projection_rank 1 hsum
  simp only [Nat.cast_one, div_one, matrixTraceReal_sum] at h1
  have h2 : ∀ i, matrixTraceReal 1 (P i) = ((P i).rank : ℝ) := fun i => by
    simpa using matrixTraceReal_projection_rank 1 (hP i)
  simp_rw [h2] at h1
  have hcast : ((∑ i, (P i).rank : ℕ) : ℝ) = ((∑ i, P i).rank : ℝ) := by
    push_cast; exact h1
  exact_mod_cast hcast.symm

/-! ## Basis Projections & Intermediate-Rank Subprojections -/

noncomputable def matrixBasisProjection (U : Matrix.unitaryGroup ι ℂ) (S : Finset ι) :
    Matrix ι ι ℂ :=
  U.val * Matrix.diagonal (fun i => if i ∈ S then (1 : ℂ) else 0) * star U.val

theorem matrixBasisProjection_isStarProjection (U : Matrix.unitaryGroup ι ℂ) (S : Finset ι) :
    IsStarProjection (matrixBasisProjection U S) := by
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => if i ∈ S then (1 : ℂ) else 0)
  have hD : IsStarProjection D := by
    refine ⟨?_, ?_⟩
    · show D * D = D
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i; by_cases hi : i ∈ S <;> simp [hi]
    · show star D = D
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      congr 1; ext i; by_cases hi : i ∈ S <;> simp [hi]
  refine ⟨?_, ?_⟩
  · show (U.val * D * star U.val) * (U.val * D * star U.val) = U.val * D * star U.val
    calc (U.val * D * star U.val) * (U.val * D * star U.val)
        = U.val * D * ((star U.val * U.val) * D) * star U.val := by simp only [Matrix.mul_assoc]
      _ = U.val * (D * D) * star U.val := by rw [Unitary.coe_star_mul_self, one_mul]; simp only [Matrix.mul_assoc]
      _ = U.val * D * star U.val := by rw [hD.isIdempotentElem.eq]
  · show star (U.val * D * star U.val) = U.val * D * star U.val
    rw [star_mul, star_mul, star_star, hD.isSelfAdjoint.star_eq, Matrix.mul_assoc]

theorem matrixBasisProjection_rank (U : Matrix.unitaryGroup ι ℂ) (S : Finset ι) :
    (matrixBasisProjection U S).rank = S.card := by
  have hP := matrixBasisProjection_isStarProjection U S
  have htr := matrixTraceReal_projection_rank 1 hP
  simp only [Nat.cast_one, div_one] at htr
  have hcalc : matrixTraceReal 1 (matrixBasisProjection U S) = (S.card : ℝ) := by
    rw [matrixBasisProjection, matrixTraceReal_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, one_mul, matrixTraceReal, Nat.cast_one, div_one,
      Matrix.trace_diagonal, Complex.re_sum]
    simp [apply_ite Complex.re]
  rw [hcalc] at htr
  exact_mod_cast htr.symm

theorem exists_matrixProjection_intermediate_rank {P Q : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P ≤ Q)
    (n : Nat) (hPn : P.rank ≤ n) (hnQ : n ≤ Q.rank) :
    ∃ R : Matrix ι ι ℂ, IsStarProjection R ∧ P ≤ R ∧ R ≤ Q ∧ R.rank = n := by
  have hQP := (projection_le_iff_mul_eq_right hP hQ).mp hPQ
  have hPQ' := (projection_le_iff_mul_eq_left hP hQ).mp hPQ
  have hD : IsStarProjection (Q - P) := by
    refine ⟨?_, hQ.isSelfAdjoint.sub hP.isSelfAdjoint⟩
    show (Q - P) * (Q - P) = Q - P
    rw [sub_mul, mul_sub, mul_sub, hQ.isIdempotentElem.eq, hP.isIdempotentElem.eq, hQP, hPQ']; abel
  have hD_rank : (Q - P).rank = Q.rank - P.rank := by
    have := matrixProjection_rank_sub_add hQ hP hPQ; omega
  have hH := hD.isSelfAdjoint.isHermitian
  let T : Finset ι := univ.filter (fun i => hH.eigenvalues i ≠ 0)
  have hTcard : T.card = (Q - P).rank := (matrix_rank_eq_nonzero_eigenvalue_card hH).symm
  have hk_le : n - P.rank ≤ T.card := by omega
  obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hk_le
  let E : Matrix ι ι ℂ := matrixBasisProjection hH.eigenvectorUnitary S
  have hE : IsStarProjection E := matrixBasisProjection_isStarProjection _ S
  have hE_le : E ≤ Q - P := by
    rw [projection_le_iff_mul_eq_left hE hD]
    have hspec := hH.spectral_theorem
    have hED : E * (Q - P) = E := by
      conv_lhs => rw [hspec]
      simp only [E, matrixBasisProjection]
      calc (hH.eigenvectorUnitary.val * Matrix.diagonal (fun i => if i ∈ S then (1 : ℂ) else 0) *
              star hH.eigenvectorUnitary.val) *
            (hH.eigenvectorUnitary.val * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
              star hH.eigenvectorUnitary.val)
          = hH.eigenvectorUnitary.val *
            (Matrix.diagonal (fun i => if i ∈ S then (1 : ℂ) else 0) *
              ((star hH.eigenvectorUnitary.val * hH.eigenvectorUnitary.val) *
                Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)))) *
            star hH.eigenvectorUnitary.val := by simp only [Matrix.mul_assoc]
        _ = hH.eigenvectorUnitary.val *
            (Matrix.diagonal (fun i => if i ∈ S then (1 : ℂ) else 0) *
              Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) *
            star hH.eigenvectorUnitary.val := by rw [Unitary.coe_star_mul_self, one_mul]
        _ = hH.eigenvectorUnitary.val * Matrix.diagonal (fun i => if i ∈ S then (1 : ℂ) else 0) *
            star hH.eigenvectorUnitary.val := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; ext i
            by_cases hi : i ∈ S
            · have hiT : hH.eigenvalues i ≠ 0 := (mem_filter.mp (hST hi)).2
              have h1 : hH.eigenvalues i = 1 := (matrixProjection_eigenvalues_mem hD i).resolve_left hiT
              simp [hi, h1]
            · simp [hi]
    exact hED
  have hPE_orth : P * E = 0 := by
    have hPD : P * (Q - P) = 0 := by rw [mul_sub, hPQ', hP.isIdempotentElem.eq, sub_self]
    exact matrixProjection_subprojections_orthogonal hP hE hP hD le_rfl hE_le hPD
  have hEP_orth : E * P = 0 := by
    have := congrArg star hPE_orth
    rwa [star_mul, hP.isSelfAdjoint.star_eq, hE.isSelfAdjoint.star_eq, star_zero] at this
  refine ⟨P + E, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, hP.isSelfAdjoint.add hE.isSelfAdjoint⟩
    show (P + E) * (P + E) = P + E
    rw [add_mul, mul_add, mul_add, hP.isIdempotentElem.eq, hE.isIdempotentElem.eq, hPE_orth, hEP_orth]
    abel
  · exact le_add_of_nonneg_right hE.nonneg
  · have := add_le_add_left hE_le P; rwa [add_comm E P, sub_add_cancel] at this
  · have hsum := matrixProjection_sum_rank ![P, E] (fun i => by fin_cases i <;> assumption)
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    rw [hsum, matrixBasisProjection_rank, hScard]; omega

/-! ## Spectral Support & Pseudoinverse -/

noncomputable def matrixRealSupport (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ => if t = 0 then (0 : ℝ) else 1) A

noncomputable def matrixRealInv (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ => if t = 0 then (0 : ℝ) else t⁻¹) A

theorem matrixRealSupport_isStarProjection (A : Matrix ι ι ℂ) :
    IsStarProjection (matrixRealSupport A) := by
  refine ⟨?_, IsSelfAdjoint.cfc⟩
  show cfc (fun t : ℝ => if t = 0 then (0 : ℝ) else 1) A *
      cfc (fun t : ℝ => if t = 0 then (0 : ℝ) else 1) A =
      cfc (fun t : ℝ => if t = 0 then (0 : ℝ) else 1) A
  rw [← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _; dsimp only; split_ifs <;> simp

theorem matrixRealInv_isSelfAdjoint (A : Matrix ι ι ℂ) : IsSelfAdjoint (matrixRealInv A) :=
  IsSelfAdjoint.cfc

theorem matrixRealSupport_mul {A : Matrix ι ι ℂ} (hA : Matrix.IsHermitian A) :
    matrixRealSupport A * A = A := by
  have hsa : IsSelfAdjoint A := hA
  conv_lhs => arg 2; rw [← cfc_id' ℝ A hsa]
  rw [matrixRealSupport, ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  calc cfc (fun x : ℝ => (if x = 0 then (0 : ℝ) else 1) * x) A
      = cfc (fun x : ℝ => x) A := by
        apply cfc_congr; intro x _; dsimp only; split_ifs with h <;> simp [h]
    _ = A := cfc_id' ℝ A hsa

theorem mul_matrixRealSupport {A : Matrix ι ι ℂ} (hA : Matrix.IsHermitian A) :
    A * matrixRealSupport A = A := by
  have := congrArg star (matrixRealSupport_mul hA)
  rwa [star_mul, (matrixRealSupport_isStarProjection A).isSelfAdjoint.star_eq,
    hA.isSelfAdjoint.star_eq] at this

theorem matrixRealInv_mul {A : Matrix ι ι ℂ} (hA : Matrix.IsHermitian A) :
    matrixRealInv A * A = matrixRealSupport A := by
  have hsa : IsSelfAdjoint A := hA
  conv_lhs => arg 2; rw [← cfc_id' ℝ A hsa]
  rw [matrixRealInv, matrixRealSupport, ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _; dsimp only; split_ifs with h <;> simp [h]

theorem mul_matrixRealInv {A : Matrix ι ι ℂ} (hA : Matrix.IsHermitian A) :
    A * matrixRealInv A = matrixRealSupport A := by
  have := congrArg star (matrixRealInv_mul hA)
  rwa [star_mul, (matrixRealInv_isSelfAdjoint A).star_eq, hA.isSelfAdjoint.star_eq,
    (matrixRealSupport_isStarProjection A).isSelfAdjoint.star_eq] at this

theorem matrixRealInv_mul_support (A : Matrix ι ι ℂ) :
    matrixRealInv A * matrixRealSupport A = matrixRealInv A := by
  rw [matrixRealInv, matrixRealSupport, ← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _; dsimp only; split_ifs <;> simp

theorem matrixRealSupport_projection {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    matrixRealSupport P = P := by
  have hsa : IsSelfAdjoint P := hP.isSelfAdjoint
  conv_rhs => rw [← cfc_id' ℝ P hsa]
  rw [matrixRealSupport]
  apply cfc_congr
  intro x hx
  have hH := hsa.isHermitian
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  rcases matrixProjection_eigenvalues_mem hP i with h | h <;> simp [h]

theorem matrixRealSupport_le_projection {d : Nat} {A b : CMatrix d}
    (hA : Matrix.IsHermitian A) (hb : IsStarProjection b) (hAb : A * b = A) :
    matrixRealSupport A ≤ b := by
  rw [projection_le_iff_mul_eq_left (matrixRealSupport_isStarProjection A) hb]
  rw [← matrixRealInv_mul hA, Matrix.mul_assoc, hAb]

/-! ## Frames & Partial Isometries -/

noncomputable def matrixProjectionFrame {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    Matrix ι {i // hP.isSelfAdjoint.isHermitian.eigenvalues i ≠ 0} ℂ :=
  fun r c => (hP.isSelfAdjoint.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) r c.1

theorem matrixProjectionFrame_initial {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    (matrixProjectionFrame hP)ᴴ * matrixProjectionFrame hP = 1 := by
  have hU := Unitary.coe_star_mul_self hP.isSelfAdjoint.isHermitian.eigenvectorUnitary
  ext i j
  have hij := congrFun (congrFun hU i.1) j.1
  simpa [matrixProjectionFrame, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    Subtype.ext_iff] using hij

theorem matrixProjectionFrame_final {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    matrixProjectionFrame hP * (matrixProjectionFrame hP)ᴴ = P := by
  have hH := hP.isSelfAdjoint.isHermitian
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  ext r s
  have hrs := congrFun (congrFun hspec r) s
  rw [hrs]
  simp only [matrixProjectionFrame, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.star_eq_conjTranspose, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Function.comp_apply]
  have hsub : ∑ x : {i // hH.eigenvalues i ≠ 0},
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) r x.1 * star ((hH.eigenvectorUnitary : Matrix ι ι ℂ) s x.1) =
      ∑ x ∈ univ.filter (fun i => hH.eigenvalues i ≠ 0),
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) r x * star ((hH.eigenvectorUnitary : Matrix ι ι ℂ) s x) :=
    (Finset.sum_subtype (univ.filter (fun i => hH.eigenvalues i ≠ 0)) (fun _ => by simp)
      (fun i => (hH.eigenvectorUnitary : Matrix ι ι ℂ) r i * star ((hH.eigenvectorUnitary : Matrix ι ι ℂ) s i))).symm
  rw [hsub]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => hH.eigenvalues i ≠ 0)]
  rw [show (∑ x ∈ univ.filter (fun i => ¬hH.eigenvalues i ≠ 0),
        (hH.eigenvectorUnitary : Matrix ι ι ℂ) r x * (RCLike.ofReal (hH.eigenvalues x) : ℂ) *
          star ((hH.eigenvectorUnitary : Matrix ι ι ℂ) s x)) = 0 from
      Finset.sum_eq_zero fun x hx => by
        have h0 : hH.eigenvalues x = 0 := not_not.mp (mem_filter.mp hx).2
        simp [h0], add_zero]
  refine sum_congr rfl fun x hx => ?_
  have hne : hH.eigenvalues x ≠ 0 := (mem_filter.mp hx).2
  have h1 : hH.eigenvalues x = 1 := (matrixProjection_eigenvalues_mem hP x).resolve_left hne
  simp [h1]

theorem matrixPartialIsometry_mul_initial {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W : Matrix ι κ ℂ} (hW : IsStarProjection (Wᴴ * W)) : W * (Wᴴ * W) = W := by
  have hsq : rectHSNorm 1 (W - W * (Wᴴ * W)) ^ 2 = 0 := by
    rw [← matrixTraceReal_gram, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      hW.isSelfAdjoint.isHermitian.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    have h1 : (Wᴴ * W) * (Wᴴ * W) = Wᴴ * W := hW.isIdempotentElem.eq
    have h2 : Wᴴ * (W * (Wᴴ * W)) = Wᴴ * W := by rw [← Matrix.mul_assoc Wᴴ W, h1]
    rw [h2, h2]
    simp
  exact (sub_eq_zero.mp ((rectHSNorm_eq_zero_iff Nat.one_pos _).mp (sq_eq_zero_iff.mp hsq))).symm

theorem matrixPartialIsometry_final_projection {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W : Matrix ι κ ℂ} (hW : IsStarProjection (Wᴴ * W)) : IsStarProjection (W * Wᴴ) := by
  refine ⟨?_, ?_⟩
  · show (W * Wᴴ) * (W * Wᴴ) = W * Wᴴ
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, ← Matrix.mul_assoc W (Wᴴ * W),
      matrixPartialIsometry_mul_initial hW]
  · show star (W * Wᴴ) = W * Wᴴ
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem exists_matrixPartialIsometry_of_rank_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Matrix κ κ ℂ} {Q : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hrank : P.rank = Q.rank) :
    ∃ W : Matrix ι κ ℂ, Wᴴ * W = P ∧ W * Wᴴ = Q := by
  have hcard : Fintype.card {i // hP.isSelfAdjoint.isHermitian.eigenvalues i ≠ 0} =
      Fintype.card {i // hQ.isSelfAdjoint.isHermitian.eigenvalues i ≠ 0} := by
    rw [Fintype.card_subtype, Fintype.card_subtype,
      ← matrix_rank_eq_nonzero_eigenvalue_card hP.isSelfAdjoint.isHermitian,
      ← matrix_rank_eq_nonzero_eigenvalue_card hQ.isSelfAdjoint.isHermitian, hrank]
  let e := Fintype.equivOfCardEq hcard
  let Fp := matrixProjectionFrame hP
  let Fq := matrixProjectionFrame hQ
  let W : Matrix ι κ ℂ := Fq * Matrix.reindex e (Equiv.refl κ) Fpᴴ
  refine ⟨W, ?_, ?_⟩
  · have h1 : Wᴴ * W = (Matrix.reindex e (Equiv.refl κ) Fpᴴ)ᴴ * ((Fqᴴ * Fq) * Matrix.reindex e (Equiv.refl κ) Fpᴴ) := by
      simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, matrixProjectionFrame_initial hQ, Matrix.one_mul, ← Matrix.conjTranspose_reindex,
      Matrix.conjTranspose_conjTranspose]
    ext a b
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
      Equiv.refl_symm, Equiv.refl_apply]
    rw [e.symm.sum_comp (fun k => Fp a k * star (Fp b k))]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun (matrixProjectionFrame_final hP) a) b
  · have h2 : W * Wᴴ = Fq * ((Matrix.reindex e (Equiv.refl κ) Fpᴴ *
        (Matrix.reindex e (Equiv.refl κ) Fpᴴ)ᴴ) * Fqᴴ) := by
      simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hmid : Matrix.reindex e (Equiv.refl κ) Fpᴴ * (Matrix.reindex e (Equiv.refl κ) Fpᴴ)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_reindex, Matrix.conjTranspose_conjTranspose]
      ext a b
      have hab := congrFun (congrFun (matrixProjectionFrame_initial hP) (e.symm a)) (e.symm b)
      simpa [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply] using hab
    rw [h2, hmid, Matrix.one_mul, matrixProjectionFrame_final hQ]

theorem rectHSNorm_mul_sq_le_of_final_le_one {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq κ]
    (r : Nat) (A : Matrix ν κ ℂ) {B : Matrix κ ι ℂ} (hB : B * Bᴴ ≤ 1) :
    rectHSNorm r (A * B) ^ 2 ≤ rectHSNorm r A ^ 2 := by
  classical
  have hsub : (1 - B * Bᴴ).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hB)
  have hconj : A * (B * Bᴴ) * Aᴴ ≤ A * Aᴴ := by
    apply sub_nonneg.mp
    have he : A * Aᴴ - A * (B * Bᴴ) * Aᴴ = A * (1 - B * Bᴴ) * Aᴴ := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    rw [he]
    exact (hsub.mul_mul_conjTranspose_same A).nonneg
  have htr := matrixTraceReal_mono r hconj
  have hL : matrixTraceReal r (A * (B * Bᴴ) * Aᴴ) = rectHSNorm r (A * B) ^ 2 := by
    rw [← matrixTraceReal_finalGram r (A * B), Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hL, matrixTraceReal_finalGram] at htr
  exact htr

theorem rectHSNorm_mul_sq_le_of_partialIsometry {κ ν : Type*} [Fintype κ] [Fintype ν]
    [DecidableEq κ] (r : Nat) (A : Matrix ν κ ℂ) {B : Matrix κ ι ℂ}
    (hB : IsStarProjection (Bᴴ * B)) : rectHSNorm r (A * B) ^ 2 ≤ rectHSNorm r A ^ 2 :=
  rectHSNorm_mul_sq_le_of_final_le_one r A (matrixPartialIsometry_final_projection hB).le_one

theorem rectHSNorm_frame_mul {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq κ]
    (r : Nat) {F : Matrix ι κ ℂ} (hF : Fᴴ * F = 1) (X : Matrix κ ν ℂ) :
    rectHSNorm r (F * X) = rectHSNorm r X := by
  have hsq : rectHSNorm r (F * X) ^ 2 = rectHSNorm r X ^ 2 := by
    rw [← matrixTraceReal_gram, ← matrixTraceReal_gram, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ F, hF, Matrix.one_mul]
  nlinarith [rectHSNorm_nonneg r (F * X), rectHSNorm_nonneg r X]

theorem rectHSNorm_mul_frame_adjoint {κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq κ]
    (r : Nat) {F : Matrix ι κ ℂ} (hF : Fᴴ * F = 1) (X : Matrix ν κ ℂ) :
    rectHSNorm r (X * Fᴴ) = rectHSNorm r X := by
  rw [← rectHSNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    rectHSNorm_frame_mul r hF, rectHSNorm_conjTranspose]

theorem exists_matrixCornerUnitary {κ : Type*} [Fintype κ] [DecidableEq κ]
    {q : Matrix ι ι ℂ} (hq : IsStarProjection q) {F : Matrix ι κ ℂ}
    (hFi : Fᴴ * F = 1) (hFf : F * Fᴴ = q) {W : Matrix ι ι ℂ}
    (hWi : Wᴴ * W = q) (hWf : W * Wᴴ = q) :
    ∃ v : Matrix.unitaryGroup κ ℂ, F * v.val * Fᴴ = W := by
  have hqW : q * W = W := by
    have h1 := matrixPartialIsometry_mul_initial (W := Wᴴ) (by rwa [Matrix.conjTranspose_conjTranspose, hWf])
    have := congrArg Matrix.conjTranspose h1
    simpa [Matrix.conjTranspose_mul, hWf, hq.isSelfAdjoint.isHermitian.eq] using this
  have hWq : W * q = W := by
    have h1 := matrixPartialIsometry_mul_initial (W := W) (by rwa [hWi])
    rwa [hWi] at h1
  let vM : Matrix κ κ ℂ := Fᴴ * W * F
  have hv1 : star vM * vM = 1 := by
    simp only [vM, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F Fᴴ, hFf, ← Matrix.mul_assoc q W, hqW,
      ← Matrix.mul_assoc Wᴴ W, hWi, ← hFf, Matrix.mul_assoc F Fᴴ F, ← Matrix.mul_assoc Fᴴ F, hFi,
      Matrix.one_mul]
  have hv2 : vM * star vM = 1 := by
    simp only [vM, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F Fᴴ, hFf, ← Matrix.mul_assoc q Wᴴ]
    have hqWh : q * Wᴴ = Wᴴ := by
      have := congrArg Matrix.conjTranspose hWq
      simpa [Matrix.conjTranspose_mul, hq.isSelfAdjoint.isHermitian.eq] using this
    rw [hqWh, ← Matrix.mul_assoc W Wᴴ, hWf, ← hFf, Matrix.mul_assoc F Fᴴ F, ← Matrix.mul_assoc Fᴴ F,
      hFi, Matrix.one_mul]
  refine ⟨⟨vM, hv1, hv2⟩, ?_⟩
  show F * (Fᴴ * W * F) * Fᴴ = W
  calc F * (Fᴴ * W * F) * Fᴴ
      = (F * Fᴴ) * W * (F * Fᴴ) := by simp only [Matrix.mul_assoc]
    _ = q * W * q := by rw [hFf]
    _ = W := by rw [hqW, hWq]

theorem matrixPartialIsometry_transport_projection {W P p : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hp : IsStarProjection p) (hW : Wᴴ * W = P) (hpP : p ≤ P) :
    IsStarProjection (W * p * Wᴴ) := by
  have hpP' := (projection_le_iff_mul_eq_left hp hP).mp hpP
  have hPp := (projection_le_iff_mul_eq_right hp hP).mp hpP
  refine ⟨?_, ?_⟩
  · show (W * p * Wᴴ) * (W * p * Wᴴ) = W * p * Wᴴ
    calc (W * p * Wᴴ) * (W * p * Wᴴ)
        = W * (p * (Wᴴ * W) * p) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (p * P * p) * Wᴴ := by rw [hW]
      _ = W * p * Wᴴ := by rw [hpP', hp.isIdempotentElem.eq]
  · show star (W * p * Wᴴ) = W * p * Wᴴ
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hp.isSelfAdjoint.isHermitian.eq, Matrix.mul_assoc]

theorem matrixTraceReal_partialIsometry_transport (r : Nat) {W P p : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hp : IsStarProjection p) (hW : Wᴴ * W = P) (hpP : p ≤ P) :
    matrixTraceReal r (W * p * Wᴴ) = matrixTraceReal r p := by
  rw [matrixTraceReal_mul_comm, ← Matrix.mul_assoc, hW,
    (projection_le_iff_mul_eq_right hp hP).mp hpP]

theorem matrixPartialIsometry_transport_rank {W P p : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hp : IsStarProjection p) (hW : Wᴴ * W = P) (hpP : p ≤ P) :
    (W * p * Wᴴ).rank = p.rank := by
  have h1 := matrixTraceReal_projection_rank 1 (matrixPartialIsometry_transport_projection hP hp hW hpP)
  have h2 := matrixTraceReal_projection_rank 1 hp
  have h3 := matrixTraceReal_partialIsometry_transport 1 hP hp hW hpP
  simp only [Nat.cast_one, div_one] at h1 h2
  have : ((W * p * Wᴴ).rank : ℝ) = (p.rank : ℝ) := by linarith
  exact_mod_cast this

theorem matrixProjection_conjugate_le_gram {p : Matrix ι ι ℂ}
    (hp : IsStarProjection p) (W : Matrix ι ι ℂ) : W * p * Wᴴ ≤ W * Wᴴ := by
  have := star_left_conjugate_le_conjugate hp.le_one Wᴴ
  simpa [Matrix.star_eq_conjTranspose, Matrix.mul_one] using this

end ProjOrder

/-! ## Projection Distance, Diagonal Bounds, & Compression Trace Loss -/

section ProjDistance
variable {d : Nat}

theorem hsNorm_sub_sq_selfAdjoint {X Y : CMatrix d} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    hsNorm (X - Y) ^ 2 =
      (normalizedTrace (X * X)).re - 2 * (normalizedTrace (X * Y)).re + (normalizedTrace (Y * Y)).re := by
  simpa only [rectHSNorm_eq_hsNorm, matrixTraceReal, normalizedTrace_re] using
    rectHSNorm_sub_sq_hermitian d hX.isHermitian hY.isHermitian

theorem hsNorm_projection_sq {P : CMatrix d} (hP : IsStarProjection P) :
    hsNorm P ^ 2 = (normalizedTrace P).re := by
  have := congrArg Complex.re (normalizedTrace_gram P)
  rw [hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq, Complex.ofReal_re] at this
  exact this.symm

theorem matrixProjection_diagonal_bounds {P : CMatrix d} (hP : IsStarProjection P) (i : Fin d) :
    0 ≤ (P i i).re ∧ (P i i).re ≤ 1 := by
  have h0 : 0 ≤ P i i := (Matrix.nonneg_iff_posSemidef.mp hP.nonneg).diag_nonneg
  have h1 : 0 ≤ (1 - P) i i := (Matrix.nonneg_iff_posSemidef.mp hP.one_sub.nonneg).diag_nonneg
  have hr0 := (Complex.nonneg_iff.mp h0).1
  have hr1 := (Complex.nonneg_iff.mp h1).1
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at hr1
  exact ⟨hr0, by linarith⟩

theorem normalizedTrace_diagonal_mul_real (e : Fin d → ℝ) (P : CMatrix d) :
    (normalizedTrace (Matrix.diagonal (fun i => (e i : ℂ)) * P)).re =
      (∑ i, e i * (P i i).re) / (d : ℝ) := by
  rw [normalizedTrace_re, Matrix.trace, Complex.re_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp [Matrix.diag, Matrix.diagonal_mul]

theorem hsNorm_diagonal_sub_projection_sq (e : Fin d → ℝ) {P : CMatrix d} (hP : IsStarProjection P) :
    hsNorm (Matrix.diagonal (fun i => (e i : ℂ)) - P) ^ 2 =
      (∑ i, (e i ^ 2 * (1 - (P i i).re) + (1 - e i) ^ 2 * (P i i).re)) / (d : ℝ) := by
  have hDsa : IsSelfAdjoint (Matrix.diagonal (fun i => (e i : ℂ))) := by
    show star _ = _
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1; ext i; simp
  rw [hsNorm_sub_sq_selfAdjoint hDsa hP.isSelfAdjoint, Matrix.diagonal_mul_diagonal,
    hP.isIdempotentElem.eq, normalizedTrace_diagonal_mul_real]
  have hD2 : (normalizedTrace (Matrix.diagonal (fun i => ((e i : ℂ) * (e i : ℂ))))).re =
      (∑ i, e i ^ 2) / (d : ℝ) := by
    rw [normalizedTrace_re, Matrix.trace_diagonal, Complex.re_sum]
    congr 1; refine sum_congr rfl fun i _ => ?_; simp [sq]
  have hPtr : (normalizedTrace P).re = (∑ i, (P i i).re) / (d : ℝ) := by
    rw [normalizedTrace_re, Matrix.trace, Complex.re_sum]; rfl
  rw [hD2, hPtr]
  have hsum : (∑ i, (e i ^ 2 * (1 - (P i i).re) + (1 - e i) ^ 2 * (P i i).re)) =
      (∑ i, e i ^ 2) - 2 * (∑ i, e i * (P i i).re) + (∑ i, (P i i).re) := by
    have hpt : ∀ i : Fin d, e i ^ 2 * (1 - (P i i).re) + (1 - e i) ^ 2 * (P i i).re =
        e i ^ 2 - 2 * (e i * (P i i).re) + (P i i).re := fun i => by ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hsum]; ring

theorem matrixProjection_trace_difference_le {P Q : CMatrix d}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    |(normalizedTrace P).re - (normalizedTrace Q).re| ≤ hsNorm (P - Q) ^ 2 := by
  have hsq : hsNorm (P - Q) ^ 2 =
      (normalizedTrace P).re + (normalizedTrace Q).re - 2 * (normalizedTrace (P * Q)).re := by
    rw [hsNorm_sub_sq_selfAdjoint hP.isSelfAdjoint hQ.isSelfAdjoint,
      hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq]; ring
  have h1 : (normalizedTrace (P * Q)).re ≤ (normalizedTrace P).re := by
    simpa [mul_one] using normalizedTrace_mul_re_mono hP.nonneg hQ.le_one
  have h2 : (normalizedTrace (P * Q)).re ≤ (normalizedTrace Q).re := by
    rw [normalizedTrace_mul_comm]
    simpa [mul_one] using normalizedTrace_mul_re_mono hQ.nonneg hP.le_one
  rw [hsq, abs_le]
  constructor <;> linarith

theorem matrixProjection_compression_hsNorm_le (P X : CMatrix d) (hP : IsStarProjection P) :
    hsNorm (P * X * P) ≤ hsNorm X := by
  have hPn : matrixOpNorm P ≤ 1 := projection_norm_le_one hP
  calc hsNorm (P * X * P)
      ≤ hsNorm (P * X) * matrixOpNorm P := hsNorm_mul_le_right (P * X) P
    _ ≤ (matrixOpNorm P * hsNorm X) * matrixOpNorm P :=
        mul_le_mul_of_nonneg_right (hsNorm_mul_le_left P X) (matrixOpNorm_nonneg P)
    _ ≤ (1 * hsNorm X) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hPn (hsNorm_nonneg X)) hPn
          (matrixOpNorm_nonneg P) (mul_nonneg zero_le_one (hsNorm_nonneg X))
    _ = hsNorm X := by ring

theorem matrixProjection_compression_trace_bound (P X : CMatrix d) (hP : IsStarProjection P)
    (hX : matrixOpNorm X ≤ 1) : hsNorm (P * X * P) ≤ Real.sqrt (normalizedTrace P).re := by
  have hPn : matrixOpNorm P ≤ 1 := projection_norm_le_one hP
  calc hsNorm (P * X * P)
      ≤ matrixOpNorm (P * X) * hsNorm P := hsNorm_mul_le_left (P * X) P
    _ ≤ (matrixOpNorm P * matrixOpNorm X) * hsNorm P :=
        mul_le_mul_of_nonneg_right (matrixOpNorm_mul_le P X) (hsNorm_nonneg P)
    _ ≤ (1 * 1) * hsNorm P :=
        mul_le_mul_of_nonneg_right (mul_le_mul hPn hX (matrixOpNorm_nonneg X) zero_le_one) (hsNorm_nonneg P)
    _ = hsNorm P := by ring
    _ = Real.sqrt (normalizedTrace P).re := by
        rw [← hsNorm_projection_sq hP, Real.sqrt_sq (hsNorm_nonneg P)]

theorem matrixProjection_compression_loss (P X : CMatrix d) (hP : IsStarProjection P)
    (hX : matrixOpNorm X ≤ 1) :
    hsNorm (X - P * X * P) ≤ Real.sqrt (2 * (normalizedTrace (1 - P)).re) := by
  have hsplit : X - P * X * P = (1 - P) * X + P * X * (1 - P) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
  have horth : normalizedTrace (star ((1 - P) * X) * (P * X * (1 - P))) = 0 := by
    rw [star_mul, hP.one_sub.isSelfAdjoint.star_eq, Matrix.mul_assoc, Matrix.mul_assoc,
      normalizedTrace_mul_comm (star X)]
    have hz : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP.isIdempotentElem.eq, sub_self]
    rw [← Matrix.mul_assoc (1 - P) P, hz, zero_mul, zero_mul, normalizedTrace_zero]
  have horth2 : normalizedTrace (star (P * X * (1 - P)) * ((1 - P) * X)) = 0 := by
    have := congrArg star horth
    rwa [← normalizedTrace_star, star_mul, star_star, star_zero] at this
  have hpyth : hsNorm (X - P * X * P) ^ 2 =
      hsNorm ((1 - P) * X) ^ 2 + hsNorm (P * X * (1 - P)) ^ 2 := by
    rw [hsplit]
    have h1 := normalizedTrace_gram ((1 - P) * X + P * X * (1 - P))
    rw [star_add, add_mul, mul_add, mul_add, normalizedTrace_add, normalizedTrace_add,
      normalizedTrace_add, horth, horth2, add_zero, zero_add, normalizedTrace_gram,
      normalizedTrace_gram, ← Complex.ofReal_add] at h1
    exact_mod_cast h1.symm
  have hb1 : hsNorm ((1 - P) * X) ≤ hsNorm (1 - P) := by
    calc hsNorm ((1 - P) * X)
        ≤ hsNorm (1 - P) * matrixOpNorm X := hsNorm_mul_le_right (1 - P) X
      _ ≤ hsNorm (1 - P) * 1 := mul_le_mul_of_nonneg_left hX (hsNorm_nonneg _)
      _ = hsNorm (1 - P) := mul_one _
  have hb2 : hsNorm (P * X * (1 - P)) ≤ hsNorm (1 - P) := by
    have hPn : matrixOpNorm P ≤ 1 := projection_norm_le_one hP
    calc hsNorm (P * X * (1 - P))
        ≤ matrixOpNorm (P * X) * hsNorm (1 - P) := hsNorm_mul_le_left (P * X) (1 - P)
      _ ≤ (matrixOpNorm P * matrixOpNorm X) * hsNorm (1 - P) :=
          mul_le_mul_of_nonneg_right (matrixOpNorm_mul_le P X) (hsNorm_nonneg _)
      _ ≤ (1 * 1) * hsNorm (1 - P) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hPn hX (matrixOpNorm_nonneg X) zero_le_one) (hsNorm_nonneg _)
      _ = hsNorm (1 - P) := by ring
  have hsq1 : hsNorm ((1 - P) * X) ^ 2 ≤ (normalizedTrace (1 - P)).re := by
    rw [← hsNorm_projection_sq hP.one_sub]
    exact pow_le_pow_left₀ (hsNorm_nonneg _) hb1 2
  have hsq2 : hsNorm (P * X * (1 - P)) ^ 2 ≤ (normalizedTrace (1 - P)).re := by
    rw [← hsNorm_projection_sq hP.one_sub]
    exact pow_le_pow_left₀ (hsNorm_nonneg _) hb2 2
  apply Real.le_sqrt_of_sq_le
  linarith

theorem matrixProjection_compression_bounds {b y : CMatrix d}
    (hb : IsStarProjection b) (hy : IsStarProjection y) :
    0 ≤ b * y * b ∧ b * y * b ≤ 1 := by
  constructor
  · have h := star_left_conjugate_nonneg hy.nonneg b
    rwa [hb.isSelfAdjoint.star_eq] at h
  · have h := star_left_conjugate_le_conjugate hy.le_one b
    rw [hb.isSelfAdjoint.star_eq, mul_one, hb.isIdempotentElem.eq] at h
    exact h.trans hb.le_one

theorem matrixCorner_mass_le_scalar_error [NeZero d] {P : CMatrix d}
    (hP : IsStarProjection P) (hne : P ≠ 0) (X : CMatrix d) :
    hsNorm X ^ 2 ≤ 2 * hsNorm (X - (normalizedTrace X / normalizedTrace P) • P) ^ 2 +
      2 * (‖normalizedTrace X‖ ^ 2 / (normalizedTrace P).re) := by
  have hp := matrixProjection_trace_re_pos hP hne
  have htr_real : normalizedTrace P = ((normalizedTrace P).re : ℂ) := by
    have := (Complex.nonneg_iff.mp (normalizedTrace_nonneg P hP.nonneg)).2
    exact Complex.ext rfl (by simp [this])
  have hnormP : ‖normalizedTrace P‖ = (normalizedTrace P).re := by
    conv_lhs => rw [htr_real]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have hsc : hsNorm ((normalizedTrace X / normalizedTrace P) • P) ^ 2 =
      ‖normalizedTrace X‖ ^ 2 / (normalizedTrace P).re := by
    rw [hsNorm_smul, mul_pow, norm_div, div_pow, hsNorm_projection_sq hP, hnormP]
    field_simp [hp.ne']
  have htri := hsNorm_add_sq_le_two (X - (normalizedTrace X / normalizedTrace P) • P)
    ((normalizedTrace X / normalizedTrace P) • P)
  rw [sub_add_cancel, hsc] at htri
  exact htri

end ProjDistance

/-! ## Orthogonal Completion, Maximal Families, Exclusion, Retained Blocks, Subprojection Loss -/

section OrthogonalFamilies
variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

noncomputable def matrixProjectionCompletion (E : μ → Matrix ι ι ℂ) : Option μ → Matrix ι ι ℂ
  | none => 1 - ∑ i, E i
  | some i => E i

@[simp] theorem matrixProjectionCompletion_none (E : μ → Matrix ι ι ℂ) :
    matrixProjectionCompletion E none = 1 - ∑ i, E i := rfl

@[simp] theorem matrixProjectionCompletion_some (E : μ → Matrix ι ι ℂ) (i : μ) :
    matrixProjectionCompletion E (some i) = E i := rfl

theorem matrixProjectionCompletion_isStarProjection (E : μ → Matrix ι ι ℂ)
    (hE : ∀ i, IsStarProjection (E i)) (horth : Pairwise (fun i j => E i * E j = 0))
    (i : Option μ) : IsStarProjection (matrixProjectionCompletion E i) := by
  cases i with
  | none => exact (matrixProjection_sum E hE horth).one_sub
  | some i => exact hE i

theorem matrixProjectionCompletion_orthogonal (E : μ → Matrix ι ι ℂ)
    (hE : ∀ i, IsStarProjection (E i)) (horth : Pairwise (fun i j => E i * E j = 0)) :
    Pairwise (fun i j => matrixProjectionCompletion E i * matrixProjectionCompletion E j = 0) := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => exact absurd rfl hab
    | some j =>
      simp only [matrixProjectionCompletion_none, matrixProjectionCompletion_some, sub_mul, one_mul,
        Finset.sum_mul]
      rw [Finset.sum_eq_single j]
      · rw [(hE j).isIdempotentElem.eq, sub_self]
      · intro k _ hkj; exact horth hkj
      · intro hj; exact absurd (mem_univ j) hj
  | some i =>
    cases b with
    | none =>
      simp only [matrixProjectionCompletion_none, matrixProjectionCompletion_some, mul_sub, mul_one,
        Finset.mul_sum]
      rw [Finset.sum_eq_single i]
      · rw [(hE i).isIdempotentElem.eq, sub_self]
      · intro k _ hki; exact horth hki.symm
      · intro hi; exact absurd (mem_univ i) hi
    | some j =>
      exact horth (fun h => hab (congrArg some h))

theorem matrixProjectionCompletion_sum (E : μ → Matrix ι ι ℂ) :
    ∑ i, matrixProjectionCompletion E i = 1 := by
  rw [Fintype.sum_option]
  simp

theorem matrixOrthogonalSum_complement_orthogonal {d : Nat} (P : μ → CMatrix d)
    (hP : ∀ i, IsStarProjection (P i)) (horth : Pairwise (fun i j => P i * P j = 0))
    {Q : CMatrix d} (hQ : IsStarProjection Q) (hle : Q ≤ 1 - ∑ i, P i) :
    ∀ i, P i * Q = 0 := by
  intro i
  have hsum := matrixProjection_sum P hP horth
  have h1 : P i * (1 - ∑ j, P j) = 0 := by
    rw [mul_sub, mul_one, Finset.mul_sum, Finset.sum_eq_single i]
    · rw [(hP i).isIdempotentElem.eq, sub_self]
    · intro j _ hji; exact horth hji.symm
    · intro hi; exact absurd (mem_univ i) hi
  exact matrixProjection_subprojections_orthogonal (hP i) hQ (hP i) hsum.one_sub le_rfl hle h1

theorem exists_matrixMaximalOrthogonalFamily {d : Nat} (B : CMatrix d → Prop)
    (hB : ∀ P, B P → IsStarProjection P ∧ P ≠ 0) :
    ∃ s : Finset (CMatrix d),
      (∀ P ∈ s, B P) ∧
      (s : Set (CMatrix d)).Pairwise (fun P Q => P * Q = 0) ∧
      ∀ Q, B Q → ¬(∀ P ∈ s, P * Q = 0) := by
  classical
  have hcard_le : ∀ s : Finset (CMatrix d), (∀ P ∈ s, B P) →
      (s : Set (CMatrix d)).Pairwise (fun P Q => P * Q = 0) → s.card ≤ d := by
    intro s hs horth
    have hr := matrixProjection_sum_rank (fun P : s => P.1)
      (fun P => (hB P.1 (hs P.1 P.2)).1)
      (fun P Q hPQ => horth P.2 Q.2 (Subtype.coe_ne_coe.mpr hPQ))
    have hpos : ∀ P : s, 1 ≤ P.1.rank := by
      intro P
      have hP := hB P.1 (hs P.1 P.2)
      by_contra h0
      have hr0 : P.1.rank = 0 := by omega
      have hsq : rectHSNorm 1 P.1 ^ 2 = 0 := by
        rw [← matrixTraceReal_gram, hP.1.isSelfAdjoint.isHermitian.eq, hP.1.isIdempotentElem.eq,
          matrixTraceReal_projection_rank 1 hP.1, hr0]; simp
      exact hP.2 ((rectHSNorm_eq_zero_iff Nat.one_pos _).mp (sq_eq_zero_iff.mp hsq))
    have hle1 : s.card ≤ ∑ P : s, P.1.rank := by
      calc s.card = ∑ _P : s, 1 := by simp
        _ ≤ ∑ P : s, P.1.rank := sum_le_sum fun P _ => hpos P
    have hle2 : (∑ P : s, P.1).rank ≤ d := by
      simpa using Matrix.rank_le_card_height (∑ P : s, P.1)
    dsimp only at hr
    omega
  -- Choose a family of maximal cardinality among valid families (bounded by d)
  let N := {k : Nat | ∃ s : Finset (CMatrix d), s.card = k ∧ (∀ P ∈ s, B P) ∧
    (s : Set (CMatrix d)).Pairwise (fun P Q => P * Q = 0)}
  have hNne : N.Nonempty := ⟨0, ∅, rfl, by simp, by simp⟩
  have hNbd : BddAbove N := ⟨d, fun k ⟨s, hsk, hs, ho⟩ => hsk ▸ hcard_le s hs ho⟩
  let m := sSup N
  have hm : m ∈ N := Nat.sSup_mem hNne hNbd
  obtain ⟨s, hscard, hsB, hsor⟩ := hm
  refine ⟨s, hsB, hsor, ?_⟩
  intro Q hQB horthQ
  have hQnot : Q ∉ s := by
    intro hQs
    have hQQ : Q * Q = 0 := horthQ Q hQs
    rw [(hB Q hQB).1.isIdempotentElem.eq] at hQQ
    exact (hB Q hQB).2 hQQ
  have hQorth_sym : ∀ P ∈ s, Q * P = 0 := by
    intro P hP
    have := congrArg star (horthQ P hP)
    rwa [star_mul, (hB P (hsB P hP)).1.isSelfAdjoint.star_eq, (hB Q hQB).1.isSelfAdjoint.star_eq,
      star_zero] at this
  have hmem : (insert Q s).card ∈ N := by
    refine ⟨insert Q s, rfl, ?_, ?_⟩
    · intro P hP
      rcases mem_insert.mp hP with rfl | hPs
      · exact hQB
      · exact hsB P hPs
    · intro P hP R hR hPR
      rcases mem_insert.mp (mem_coe.mp hP) with rfl | hPs <;>
        rcases mem_insert.mp (mem_coe.mp hR) with rfl | hRs
      · exact absurd rfl hPR
      · exact hQorth_sym R hRs
      · exact horthQ P hPs
      · exact hsor hPs hRs hPR
  have hle : (insert Q s).card ≤ m := le_csSup hNbd hmem
  rw [card_insert_of_notMem hQnot, hscard] at hle
  omega

theorem exists_matrixProjection_excluding_two {d : Nat} (B C : CMatrix d → Prop)
    (hB : ∀ P, B P → IsStarProjection P ∧ P ≠ 0)
    (hC : ∀ P, C P → IsStarProjection P ∧ P ≠ 0)
    (b c : ℝ)
    (hBt : ∀ s : Finset (CMatrix d), (∀ P ∈ s, B P) →
      (s : Set (CMatrix d)).Pairwise (fun P Q => P * Q = 0) →
      (∑ P ∈ s, (normalizedTrace P).re) ≤ b)
    (hCt : ∀ s : Finset (CMatrix d), (∀ P ∈ s, C P) →
      (s : Set (CMatrix d)).Pairwise (fun P Q => P * Q = 0) →
      (∑ P ∈ s, (normalizedTrace P).re) ≤ c) :
    ∃ R : CMatrix d, IsStarProjection R ∧
      (normalizedTrace (1 - R)).re ≤ b + c ∧
      (normalizedTrace (1 - R)).re ≤ 1 ∧
      ∀ P, IsStarProjection P → P ≤ R → ¬B P ∧ ¬C P := by
  classical
  let BC : CMatrix d → Prop := fun P => B P ∨ C P
  have hBC : ∀ P, BC P → IsStarProjection P ∧ P ≠ 0 := fun P h => h.elim (hB P) (hC P)
  obtain ⟨s, hsBC, hsor, hmax⟩ := exists_matrixMaximalOrthogonalFamily BC hBC
  have hS : IsStarProjection (∑ P ∈ s, P) := by
    have := matrixProjection_sum (fun P : s => P.1) (fun P => (hBC P.1 (hsBC P.1 P.2)).1)
      (fun P Q hPQ => hsor P.2 Q.2 (Subtype.coe_ne_coe.mpr hPQ))
    dsimp only at this
    rwa [Finset.sum_coe_sort s (f := fun P => P)] at this
  refine ⟨1 - ∑ P ∈ s, P, hS.one_sub, ?_, ?_, ?_⟩
  · rw [sub_sub_cancel, normalizedTrace_sum, Complex.re_sum]
    let sB := s.filter B
    let sC := s.filter (fun P => ¬B P)
    have hsplit : ∑ P ∈ s, (normalizedTrace P).re =
        (∑ P ∈ sB, (normalizedTrace P).re) + (∑ P ∈ sC, (normalizedTrace P).re) :=
      (Finset.sum_filter_add_sum_filter_not s B _).symm
    rw [hsplit]
    have hB_le : ∑ P ∈ sB, (normalizedTrace P).re ≤ b :=
      hBt sB (fun P hP => (mem_filter.mp hP).2)
        (hsor.mono (by intro P hP; exact (mem_filter.mp hP).1))
    have hC_le : ∑ P ∈ sC, (normalizedTrace P).re ≤ c :=
      hCt sC (fun P hP => (hsBC P (mem_filter.mp hP).1).resolve_left (mem_filter.mp hP).2)
        (hsor.mono (by intro P hP; exact (mem_filter.mp hP).1))
    linarith
  · rw [sub_sub_cancel]
    by_cases hd : d = 0
    · subst hd; simp [normalizedTrace]
    · haveI : NeZero d := ⟨hd⟩
      have := normalizedTrace_re_mono hS.le_one
      rwa [normalizedTrace_one, Complex.one_re] at this
  · intro P hP hPR
    have horthP : ∀ Q ∈ s, Q * P = 0 := by
      have h := matrixOrthogonalSum_complement_orthogonal (fun Q : s => Q.1)
        (fun Q => (hBC Q.1 (hsBC Q.1 Q.2)).1)
        (fun Q R hQR => hsor Q.2 R.2 (Subtype.coe_ne_coe.mpr hQR)) hP
        (by dsimp only; rwa [Finset.sum_coe_sort s (f := fun P => P)])
      intro Q hQs; exact h ⟨Q, hQs⟩
    exact ⟨fun hBP => hmax P (Or.inl hBP) horthP, fun hCP => hmax P (Or.inr hCP) horthP⟩

noncomputable def matrixRetainedBlockProjection {d : Nat} (E : μ → CMatrix d) (S : Finset μ) :
    CMatrix d := 1 - ∑ i ∈ S, E i

theorem matrixRetainedBlockProjection_isStarProjection {d : Nat} (E : μ → CMatrix d) (S : Finset μ)
    (hE : ∀ i, IsStarProjection (E i)) (horth : Pairwise (fun i j => E i * E j = 0)) :
    IsStarProjection (matrixRetainedBlockProjection E S) := by
  have hS : IsStarProjection (∑ i ∈ S, E i) := by
    have := matrixProjection_sum (fun i : S => E i.1) (fun i => hE i.1)
      (fun i j hij => horth (Subtype.coe_ne_coe.mpr hij))
    rwa [Finset.sum_coe_sort S] at this
  exact hS.one_sub

theorem matrixRetainedBlockProjection_trace {d : Nat} (E : μ → CMatrix d) (S : Finset μ) :
    (normalizedTrace (1 - matrixRetainedBlockProjection E S)).re =
      ∑ i ∈ S, (normalizedTrace (E i)).re := by
  rw [matrixRetainedBlockProjection, sub_sub_cancel, normalizedTrace_sum, Complex.re_sum]

theorem matrixRetainedBlockProjection_sum {d : Nat} (E : μ → CMatrix d) (S : Finset μ)
    (hsum : ∑ i, E i = 1) :
    matrixRetainedBlockProjection E S = ∑ i ∈ univ \ S, E i := by
  rw [matrixRetainedBlockProjection, ← hsum]
  have h := Finset.sum_sdiff (Finset.subset_univ S) (f := E)
  rw [← h]; abel

theorem matrixSubprojection_sum_trace_loss {d : Nat} (E q : μ → CMatrix d)
    (hE : ∀ i, IsStarProjection (E i)) (hq : ∀ i, IsStarProjection (q i))
    (horth : Pairwise (fun i j => E i * E j = 0)) (hle : ∀ i, q i ≤ E i)
    (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (hmass : ∀ i, (1 - epsilon) * (normalizedTrace (E i)).re ≤ (normalizedTrace (q i)).re) :
    IsStarProjection (∑ i, q i) ∧ (∑ i, q i) ≤ (∑ i, E i) ∧
      (normalizedTrace (1 - ∑ i, q i)).re ≤ (normalizedTrace (1 - ∑ i, E i)).re + epsilon := by
  have horth_q : Pairwise (fun i j => q i * q j = 0) := fun i j hij =>
    matrixProjection_subprojections_orthogonal (hq i) (hq j) (hE i) (hE j) (hle i) (hle j) (horth hij)
  refine ⟨matrixProjection_sum q hq horth_q, sum_le_sum fun i _ => hle i, ?_⟩
  have hsumE_le : (∑ i, (normalizedTrace (E i)).re) ≤ 1 := by
    by_cases hd : d = 0
    · subst hd; simp [normalizedTrace]
    · haveI : NeZero d := ⟨hd⟩
      have h1 := normalizedTrace_re_mono (matrixProjection_sum E hE horth).le_one
      rwa [normalizedTrace_one, Complex.one_re, normalizedTrace_sum, Complex.re_sum] at h1
  have hsum_mass : (1 - epsilon) * (∑ i, (normalizedTrace (E i)).re) ≤
      ∑ i, (normalizedTrace (q i)).re := by
    rw [Finset.mul_sum]; exact sum_le_sum fun i _ => hmass i
  simp only [normalizedTrace_sub, Complex.sub_re, normalizedTrace_sum, Complex.re_sum]
  nlinarith

end OrthogonalFamilies

/-! ## Positive-Part Trace Variational Formula & Conditional Expectation -/

section PosPartAndExpect
variable {d : Nat}

theorem matrix_posPart_eq_cfc (A : CMatrix d) : A⁺ = cfc (fun t : ℝ => max t 0) A := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc]
  rfl

theorem matrix_one_sub_posPart_cfc {S : CMatrix d} (hS : IsSelfAdjoint S)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (1 - cfc f S)⁺ = cfc (fun t => max (1 - f t) 0) S := by
  rw [matrix_posPart_eq_cfc]
  have h1 : 1 - cfc f S = cfc (fun t : ℝ => 1 - f t) S := by
    rw [cfc_sub _ _ S (by fun_prop) (by fun_prop), cfc_const 1 S, map_one]
  rw [h1]
  exact (cfc_comp (g := fun x : ℝ => max x 0) (f := fun t : ℝ => 1 - f t) (a := S)
    (hg := by fun_prop) (hf := by fun_prop)).symm

theorem normalizedTrace_posPart_variational {A : CMatrix d} (hA : Matrix.IsHermitian A) :
    ∃ Q : CMatrix d, IsStarProjection Q ∧
      (normalizedTrace (A * Q)).re = (normalizedTrace A⁺).re ∧
      ∀ R : CMatrix d, 0 ≤ R → R ≤ 1 → (normalizedTrace (A * R)).re ≤ (normalizedTrace (A * Q)).re := by
  have hsa : IsSelfAdjoint A := hA
  let Q : CMatrix d := cfc (fun t : ℝ => if 0 ≤ t then (1 : ℝ) else 0) A
  have hQ : IsStarProjection Q := by
    refine ⟨?_, IsSelfAdjoint.cfc⟩
    show Q * Q = Q
    rw [← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
    apply cfc_congr; intro x _; dsimp only; split_ifs <;> simp
  have hAQ : A * Q = A⁺ := by
    rw [matrix_posPart_eq_cfc]
    conv_lhs => arg 1; rw [← cfc_id' ℝ A hsa]
    rw [← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
    apply cfc_congr
    intro x _
    dsimp only
    by_cases hx : 0 ≤ x
    · simp [hx]
    · simp [hx, le_of_lt (not_le.mp hx)]
  have hAle : A ≤ A⁺ := by
    rw [matrix_posPart_eq_cfc]
    conv_lhs => rw [← cfc_id' ℝ A hsa]
    exact cfc_mono (hf := A.finite_real_spectrum.continuousOn _)
      (hg := A.finite_real_spectrum.continuousOn _) fun x _ => le_max_left x 0
  refine ⟨Q, hQ, by rw [hAQ], fun R hR0 hR1 => ?_⟩
  rw [hAQ]
  have h1 : (normalizedTrace (A * R)).re ≤ (normalizedTrace (A⁺ * R)).re := by
    rw [normalizedTrace_mul_comm A R, normalizedTrace_mul_comm A⁺ R]
    exact normalizedTrace_mul_re_mono hR0 hAle
  have h2 : (normalizedTrace (A⁺ * R)).re ≤ (normalizedTrace (A⁺ * 1)).re :=
    normalizedTrace_mul_re_mono (CFC.posPart_nonneg A) hR1
  rw [mul_one] at h2
  exact h1.trans h2

theorem normalizedTrace_posPart_add_le {A B : CMatrix d}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    (normalizedTrace (A + B)⁺).re ≤ (normalizedTrace A⁺).re + (normalizedTrace B⁺).re := by
  obtain ⟨Q, hQ, hQeq, _⟩ := normalizedTrace_posPart_variational (hA.add hB).isHermitian
  obtain ⟨QA, _, hQAeq, hQAmax⟩ := normalizedTrace_posPart_variational hA.isHermitian
  obtain ⟨QB, _, hQBeq, hQBmax⟩ := normalizedTrace_posPart_variational hB.isHermitian
  rw [← hQeq, add_mul, normalizedTrace_add, Complex.add_re, ← hQAeq, ← hQBeq]
  exact add_le_add (hQAmax Q hQ.nonneg hQ.le_one) (hQBmax Q hQ.nonneg hQ.le_one)

theorem normalizedTrace_posPart_sum_le {ι : Type*} (s : Finset ι) (A : ι → CMatrix d)
    (hA : ∀ i ∈ s, IsSelfAdjoint (A i)) :
    (normalizedTrace (∑ i ∈ s, A i)⁺).re ≤ ∑ i ∈ s, (normalizedTrace (A i)⁺).re := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [matrix_posPart_eq_cfc]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have hsa : IsSelfAdjoint (A a) := hA a (mem_insert_self a s)
    have hss : IsSelfAdjoint (∑ i ∈ s, A i) := by
      show star (∑ i ∈ s, A i) = ∑ i ∈ s, A i
      rw [star_sum]
      exact sum_congr rfl fun i hi => (hA i (mem_insert_of_mem hi)).star_eq
    exact (normalizedTrace_posPart_add_le hsa hss).trans
      (add_le_add le_rfl (ih fun i hi => hA i (mem_insert_of_mem hi)))

/-! ### Conditional Expectation (`matrixTraceProjection`) -/

section TraceProj
variable [NeZero d] (S : StarSubalgebra ℂ (CMatrix d))

def matrixTraceSubmodule : Submodule ℂ (FiniteMatrixHilbert d) :=
  S.toSubalgebra.toSubmodule.comap (finiteMatrixHilbertEquiv d).symm.toLinearMap

noncomputable def matrixTraceProjection : CMatrix d →ₗ[ℂ] CMatrix d :=
  (finiteMatrixHilbertEquiv d).symm.toLinearMap.comp
    ((matrixTraceSubmodule S).starProjection.toLinearMap.comp (finiteMatrixHilbertEquiv d).toLinearMap)

theorem matrixTraceProjection_embedding (X : CMatrix d) :
    finiteMatrixHilbertEquiv d (matrixTraceProjection S X) =
      (matrixTraceSubmodule S).starProjection (finiteMatrixHilbertEquiv d X) :=
  (finiteMatrixHilbertEquiv d).apply_symm_apply _

theorem matrixTraceProjection_mem (X : CMatrix d) : matrixTraceProjection S X ∈ S :=
  (matrixTraceSubmodule S).starProjection_apply_mem (finiteMatrixHilbertEquiv d X)

theorem matrixTraceProjection_eq_self (X : CMatrix d) (hX : X ∈ S) :
    matrixTraceProjection S X = X := by
  apply (finiteMatrixHilbertEquiv d).injective
  rw [matrixTraceProjection_embedding]
  exact (matrixTraceSubmodule S).starProjection_eq_self_iff.mpr hX

theorem matrixTraceProjection_hsNorm_le (X : CMatrix d) :
    hsNorm (matrixTraceProjection S X) ≤ hsNorm X := by
  rw [← finiteMatrixHilbert_norm d (matrixTraceProjection S X), matrixTraceProjection_embedding,
    ← finiteMatrixHilbert_norm d X]
  exact (matrixTraceSubmodule S).norm_starProjection_apply_le _

theorem matrixTraceProjection_orthogonal (X B : CMatrix d) (hB : B ∈ S) :
    normalizedTrace (star B * (X - matrixTraceProjection S X)) = 0 := by
  have hmem : finiteMatrixHilbertEquiv d B ∈ matrixTraceSubmodule S := hB
  have horth := Submodule.inner_right_of_mem_orthogonal hmem
    (Submodule.sub_starProjection_mem_orthogonal (K := matrixTraceSubmodule S)
      (finiteMatrixHilbertEquiv d X))
  rw [← matrixTraceProjection_embedding, ← map_sub, finiteMatrixHilbert_inner] at horth
  exact horth

theorem matrixTraceProjection_unique (X Z : CMatrix d) (hZ : Z ∈ S)
    (horth : ∀ B ∈ S, normalizedTrace (star B * (X - Z)) = 0) :
    matrixTraceProjection S X = Z := by
  have hdiff_mem : matrixTraceProjection S X - Z ∈ S :=
    S.sub_mem (matrixTraceProjection_mem S X) hZ
  have h0 : normalizedTrace (star (matrixTraceProjection S X - Z) * (matrixTraceProjection S X - Z)) = 0 := by
    have h1 := horth (matrixTraceProjection S X - Z) hdiff_mem
    have h2 := matrixTraceProjection_orthogonal S X (matrixTraceProjection S X - Z) hdiff_mem
    have hsub : matrixTraceProjection S X - Z = (X - Z) - (X - matrixTraceProjection S X) := by abel
    conv_lhs => arg 1; arg 2; rw [hsub]
    rw [mul_sub, normalizedTrace_sub, h1, h2, sub_zero]
  rw [normalizedTrace_gram] at h0
  have hsq : hsNorm (matrixTraceProjection S X - Z) ^ 2 = 0 := by exact_mod_cast h0
  exact sub_eq_zero.mp ((hsNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp hsq))

theorem matrixTraceProjection_star (X : CMatrix d) :
    matrixTraceProjection S (star X) = star (matrixTraceProjection S X) := by
  apply matrixTraceProjection_unique S (star X) (star (matrixTraceProjection S X))
    (star_mem (matrixTraceProjection_mem S X))
  intro B hB
  have h1 := matrixTraceProjection_orthogonal S X (star B) (star_mem hB)
  have h2 := congrArg star h1
  rw [← normalizedTrace_star, star_mul, star_star, star_sub, star_zero,
    normalizedTrace_mul_comm] at h2
  exact h2

theorem matrixTraceProjection_nonneg {X : CMatrix d} (hX : 0 ≤ X) :
    0 ≤ matrixTraceProjection S X := by
  open scoped MIPStar.Connes.AltPort.CPCompat Matrix.Norms.L2Operator in
  have hsa : IsSelfAdjoint (matrixTraceProjection S X) := by
    show star (matrixTraceProjection S X) = matrixTraceProjection S X
    rw [← matrixTraceProjection_star, hX.isSelfAdjoint.star_eq]
  haveI : IsClosed (S : Set (CMatrix d)) := S.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  set N := (matrixTraceProjection S X)⁻
  have hNmem : N ∈ S := negPart_mem_closed (matrixTraceProjection_mem S X) hsa
  have hN0 : 0 ≤ N := CFC.negPart_nonneg (matrixTraceProjection S X)
  have horth : normalizedTrace (star N * (X - matrixTraceProjection S X)) = 0 :=
    matrixTraceProjection_orthogonal S X N hNmem
  have hNsa : IsSelfAdjoint N := hN0.isSelfAdjoint
  rw [hNsa.star_eq, mul_sub, normalizedTrace_sub, sub_eq_zero] at horth
  have hNX : 0 ≤ (normalizedTrace (N * X)).re :=
    (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg N X hN0 hX)).1
  have hNE : N * matrixTraceProjection S X = -(N * N) := by
    have hsplit := CFC.posPart_sub_negPart (matrixTraceProjection S X) hsa
    have hmul0 : (matrixTraceProjection S X)⁻ * (matrixTraceProjection S X)⁺ = 0 := by
      have := CFC.posPart_mul_negPart (matrixTraceProjection S X)
      have hst := congrArg star this
      rwa [star_mul, (CFC.negPart_nonneg (matrixTraceProjection S X)).isSelfAdjoint.star_eq,
        (CFC.posPart_nonneg (matrixTraceProjection S X)).isSelfAdjoint.star_eq, star_zero] at hst
    conv_lhs => rw [← hsplit]
    rw [mul_sub, hmul0, zero_sub]
  have hsq0 : hsNorm N ^ 2 ≤ 0 := by
    have hre := congrArg Complex.re horth
    rw [hNE, ← neg_one_smul ℂ, normalizedTrace_smul] at hre
    have hg : normalizedTrace (N * N) = ((hsNorm N ^ 2 : ℝ) : ℂ) := by
      simpa [hNsa.star_eq] using normalizedTrace_gram N
    rw [hg, Complex.mul_re, Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im] at hre
    linarith
  have hNzero : N = 0 := (hsNorm_eq_zero_iff N).mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
  have hsplit := CFC.posPart_sub_negPart (matrixTraceProjection S X) hsa
  rw [show (matrixTraceProjection S X)⁻ = 0 from hNzero, sub_zero] at hsplit
  rw [← hsplit]
  exact CFC.posPart_nonneg (matrixTraceProjection S X)

theorem matrixTraceProjection_matrixOpNorm_le (X : CMatrix d) :
    matrixOpNorm (matrixTraceProjection S X) ≤ matrixOpNorm X := by
  open scoped MIPStar.Connes.AltPort.CPCompat Matrix.Norms.L2Operator in
  -- Unital positive linear map on a C*-algebra has norm ≤ 1 (via 2×2 Hermitian dilation or Kadison)
  -- Even simpler: self-adjoint part first, then for general X use ‖E(X)‖ ≤ ‖X‖ via real/imag or
  -- positive-map dilation! Actually for any self-adjoint A, -‖A‖•1 ≤ A ≤ ‖A‖•1 ⇒ -‖A‖•1 ≤ E(A) ≤ ‖A‖•1
  -- ⇒ ‖E(A)‖ ≤ ‖A‖! For general X, apply to the self-adjoint dilation or use the unitary extreme points?
  -- Even simpler: for any unit vectors u, v ∈ ℂ^d, ⟨u, E(X) v⟩? No, E is positive and unital AND
  -- actually completely positive! Because E is the orthogonal projection onto S, its amplification
  -- E_k is the orthogonal projection onto M_k(S), hence positive, hence E is UCP, so ‖E(X)‖ ≤ ‖X‖!
  -- Even simpler (10 lines!): use Russo-Dye or 2×2 block trick directly on M_2(S) ⊆ CMatrix (d+d)!
  let S2 : StarSubalgebra ℂ (CMatrix (d + d)) :=
    { carrier := {M | ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, ∃ D ∈ S, M = matrixDoubleBlocks d A B C D}
      mul_mem' := by
        rintro _ _ ⟨A,hA,B,hB,C,hC,D,hD,rfl⟩ ⟨E,hE,F,hF,G,hG,H,hH,rfl⟩
        exact ⟨_, S.add_mem (S.mul_mem hA hE) (S.mul_mem hB hG),
          _, S.add_mem (S.mul_mem hA hF) (S.mul_mem hB hH),
          _, S.add_mem (S.mul_mem hC hE) (S.mul_mem hD hG),
          _, S.add_mem (S.mul_mem hC hF) (S.mul_mem hD hH), matrixDoubleBlocks_mul d _ _ _ _ _ _ _ _⟩
      one_mem' := ⟨1, S.one_mem, 0, S.zero_mem, 0, S.zero_mem, 1, S.one_mem, (matrixDoubleBlocks_one d).symm⟩
      add_mem' := by
        rintro _ _ ⟨A,hA,B,hB,C,hC,D,hD,rfl⟩ ⟨E,hE,F,hF,G,hG,H,hH,rfl⟩
        refine ⟨A+E, S.add_mem hA hE, B+F, S.add_mem hB hF, C+G, S.add_mem hC hG, D+H, S.add_mem hD hH, ?_⟩
        rw [matrixDoubleBlocks, matrixDoubleBlocks, matrixDoubleBlocks, ← map_add]
        congr 1; ext i j; cases i <;> cases j <;> simp
      zero_mem' := ⟨0, S.zero_mem, 0, S.zero_mem, 0, S.zero_mem, 0, S.zero_mem, by
        rw [matrixDoubleBlocks, ← map_zero (matrixSumReindex d)]; congr 1; ext i j; cases i <;> cases j <;> simp⟩
      algebraMap_mem' := fun r => ⟨algebraMap ℂ (CMatrix d) r, S.algebraMap_mem r, 0, S.zero_mem,
        0, S.zero_mem, algebraMap ℂ (CMatrix d) r, S.algebraMap_mem r, by
        ext i j
        simp only [matrixDoubleBlocks, matrixSumReindex, Matrix.reindexLinearEquiv_apply,
          Matrix.reindex_apply, Matrix.submatrix_apply, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_apply, Matrix.one_apply]
        cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
          simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
            Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
            show i = j ↔ finSumFinEquiv.symm i = finSumFinEquiv.symm j from finSumFinEquiv.symm.injective.eq_iff.symm,
            hi, hj]⟩
      star_mem' := by
        rintro _ ⟨A,hA,B,hB,C,hC,D,hD,rfl⟩
        exact ⟨star A, star_mem hA, star C, star_mem hC, star B, star_mem hB, star D, star_mem hD,
          matrixDoubleBlocks_star d A B C D⟩ }
  haveI : NeZero (d + d) := ⟨by have := NeZero.ne d; omega⟩
  have hproj2 : ∀ A B C D : CMatrix d,
      matrixTraceProjection S2 (matrixDoubleBlocks d A B C D) =
        matrixDoubleBlocks d (matrixTraceProjection S A) (matrixTraceProjection S B)
          (matrixTraceProjection S C) (matrixTraceProjection S D) := by
    intro A B C D
    apply matrixTraceProjection_unique S2 _ _ ⟨_, matrixTraceProjection_mem S A,
      _, matrixTraceProjection_mem S B, _, matrixTraceProjection_mem S C,
      _, matrixTraceProjection_mem S D, rfl⟩
    rintro _ ⟨P,hP,Q,hQ,R,hR,T,hT,rfl⟩
    rw [matrixDoubleBlocks_sub, matrixDoubleBlocks_star, matrixDoubleBlocks_mul]
    have htr_blk : ∀ X1 X2 X3 X4 : CMatrix d,
        normalizedTrace (matrixDoubleBlocks d X1 X2 X3 X4) =
          (normalizedTrace X1 + normalizedTrace X4) / 2 := by
      intro X1 X2 X3 X4
      have h1 : (matrixDoubleBlocks d X1 X2 X3 X4).trace = X1.trace + X4.trace := by
        rw [matrixDoubleBlocks, matrixSumReindex, Matrix.trace, Matrix.trace, Matrix.trace]
        rw [← finSumFinEquiv.sum_comp]
        simp [Fintype.sum_sum_type, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [normalizedTrace, normalizedTrace, normalizedTrace, h1]
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
      push_cast; field_simp; ring
    rw [htr_blk, normalizedTrace_add, normalizedTrace_add,
      matrixTraceProjection_orthogonal S A P hP, matrixTraceProjection_orthogonal S C R hR,
      matrixTraceProjection_orthogonal S B Q hQ, matrixTraceProjection_orthogonal S D T hT]
    simp
  -- Apply positivity of matrixTraceProjection S2 to [[‖X‖•1, X], [X*, ‖X‖•1]] ≥ 0!
  set r : ℝ := ‖X‖
  let M : CMatrix (d + d) := matrixDoubleBlocks d ((r : ℂ) • 1) X (star X) ((r : ℂ) • 1)
  have hM0 : 0 ≤ M := by
    rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    -- Show M = matrixSumReindex (fromBlocks (r•1) X X* (r•1)) is PosSemidef via Cauchy-Schwarz!
    have hH : M.IsHermitian := by
      change star M = M
      simp only [M, matrixDoubleBlocks_star, star_smul, star_one, star_star, Complex.star_def,
        Complex.conj_ofReal]
    refine ⟨hH, fun v => ?_⟩
    -- Unfold v via finSumFinEquiv into (u, w) ∈ (Fin d → ℂ) × (Fin d → ℂ)
    let u : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun i => v (finSumFinEquiv (Sum.inl i)))
    let w : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun i => v (finSumFinEquiv (Sum.inr i)))
    have hquad : star v ⬝ᵥ (M *ᵥ v) =
        (r : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) + (r : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) +
        inner ℂ u ((Matrix.toEuclideanLin X) w) + star (inner ℂ u ((Matrix.toEuclideanLin X) w)) := by
      have hmv : M *ᵥ v = fun k =>
          match finSumFinEquiv.symm k with
          | Sum.inl i => (r : ℂ) * u i + (X *ᵥ w.ofLp) i
          | Sum.inr i => (star X *ᵥ u.ofLp) i + (r : ℂ) * w i := by
        ext k
        simp only [M, matrixDoubleBlocks, matrixSumReindex, Matrix.mulVec, dotProduct]
        change ∑ j, (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks ((r : ℂ) • 1) X (star X) ((r : ℂ) • 1))) k j * v j = _
        rw [← finSumFinEquiv.sum_comp]
        simp only [Fintype.sum_sum_type, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply]
        cases h : finSumFinEquiv.symm k with
        | inl i =>
          simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply, u, w,
            Matrix.mulVec, dotProduct]
        | inr i =>
          simp [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, u, w,
            Matrix.mulVec, dotProduct]
      rw [dotProduct, ← finSumFinEquiv.sum_comp]
      simp only [Fintype.sum_sum_type, hmv, Equiv.symm_apply_apply, Pi.star_apply]
      have hu2 : ∑ i : Fin d, star (u i) * ((r : ℂ) * u i) = (r : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum, Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      have hw2 : ∑ i : Fin d, star (w i) * ((r : ℂ) * w i) = (r : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum, Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      have hin1 : ∑ i : Fin d, star (u i) * (X *ᵥ w.ofLp) i = inner ℂ u ((Matrix.toEuclideanLin X) w) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, Matrix.toEuclideanLin_apply, mul_comm]
      have hin2 : ∑ i : Fin d, star (w i) * (star X *ᵥ u.ofLp) i =
          star (inner ℂ u ((Matrix.toEuclideanLin X) w)) := by
        rw [← hin1, star_sum]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, star_mul, star_sum,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [star_star]; ring
      simp only [mul_add, Finset.sum_add_distrib]
      change (∑ i, star (u i) * ((r : ℂ) * u i)) + (∑ i, star (u i) * (X *ᵥ w.ofLp) i) +
        ((∑ i, star (w i) * (star X *ᵥ u.ofLp) i) + (∑ i, star (w i) * ((r : ℂ) * w i))) = _
      rw [hu2, hw2, hin1, hin2]; ring
    rw [hquad, Complex.nonneg_iff]
    have hcs : |(inner ℂ u ((Matrix.toEuclideanLin X) w)).re| ≤ r * ‖u‖ * ‖w‖ := by
      calc |(inner ℂ u ((Matrix.toEuclideanLin X) w)).re|
          ≤ ‖inner ℂ u ((Matrix.toEuclideanLin X) w)‖ := Complex.abs_re_le_norm _
        _ ≤ ‖u‖ * ‖(Matrix.toEuclideanLin X) w‖ := norm_inner_le_norm _ _
        _ ≤ ‖u‖ * (r * ‖w‖) := by
            gcongr
            rw [show r = ‖(Matrix.toEuclideanLin X).toContinuousLinearMap‖ from Matrix.l2_opNorm_def X]
            exact (Matrix.toEuclideanLin X).toContinuousLinearMap.le_opNorm w
        _ = r * ‖u‖ * ‖w‖ := by ring
    constructor
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.star_def, Complex.conj_re]
      have habs := neg_abs_le (inner ℂ u ((Matrix.toEuclideanLin X) w)).re
      nlinarith [sq_nonneg (‖u‖ - ‖w‖), norm_nonneg X]
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_mul, add_zero, Complex.star_def, Complex.conj_im]; ring
  have hEM0 : 0 ≤ matrixTraceProjection S2 M := matrixTraceProjection_nonneg S2 hM0
  rw [show M = matrixDoubleBlocks d ((r : ℂ) • 1) X (star X) ((r : ℂ) • 1) from rfl, hproj2,
    map_smul, matrixTraceProjection_eq_self S 1 S.one_mem, matrixTraceProjection_star] at hEM0
  -- From [[r•1, E(X)], [E(X)*, r•1]] ≥ 0, conclude ‖E(X)‖ ≤ r!
  show ‖matrixTraceProjection S X‖ ≤ r
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X)
  intro w
  by_cases hw : ‖(Matrix.toEuclideanLin (matrixTraceProjection S X)) w‖ = 0
  · change ‖(Matrix.toEuclideanLin (matrixTraceProjection S X)) w‖ ≤ _
    rw [hw]; exact mul_nonneg (norm_nonneg X) (norm_nonneg w)
  let z : EuclideanSpace ℂ (Fin d) := (Matrix.toEuclideanLin (matrixTraceProjection S X)) w
  have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hw)
  let u : EuclideanSpace ℂ (Fin d) := ((-(‖w‖ / ‖z‖ : ℝ) : ℂ)) • z
  let v : Fin (d + d) → ℂ := fun k => match finSumFinEquiv.symm k with
    | Sum.inl i => u i
    | Sum.inr i => w i
  have hpos := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (Matrix.nonneg_iff_posSemidef.mp hEM0)).2 v
  have hquad : (star v ⬝ᵥ (matrixDoubleBlocks d ((r : ℂ) • 1) (matrixTraceProjection S X)
      (star (matrixTraceProjection S X)) ((r : ℂ) • 1) *ᵥ v)).re =
      r * ‖u‖ ^ 2 + r * ‖w‖ ^ 2 + 2 * (inner ℂ u z).re := by
    have hmv : matrixDoubleBlocks d ((r : ℂ) • 1) (matrixTraceProjection S X)
        (star (matrixTraceProjection S X)) ((r : ℂ) • 1) *ᵥ v = fun k =>
        match finSumFinEquiv.symm k with
        | Sum.inl i => (r : ℂ) * u i + ((matrixTraceProjection S X) *ᵥ w.ofLp) i
        | Sum.inr i => (star (matrixTraceProjection S X) *ᵥ u.ofLp) i + (r : ℂ) * w i := by
      ext k
      simp only [matrixDoubleBlocks, matrixSumReindex, Matrix.mulVec, dotProduct]
      change ∑ j, (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks ((r : ℂ) • 1) (matrixTraceProjection S X)
          (star (matrixTraceProjection S X)) ((r : ℂ) • 1))) k j * v j = _
      rw [← finSumFinEquiv.sum_comp]
      simp only [Fintype.sum_sum_type, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, v]
      cases h : finSumFinEquiv.symm k with
      | inl i => simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply,
          Matrix.mulVec, dotProduct]
      | inr i => simp [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
          Matrix.mulVec, dotProduct]
    have hsum : star v ⬝ᵥ (matrixDoubleBlocks d ((r : ℂ) • 1) (matrixTraceProjection S X)
        (star (matrixTraceProjection S X)) ((r : ℂ) • 1) *ᵥ v) =
        (r : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) + (r : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) +
        inner ℂ u z + star (inner ℂ u z) := by
      rw [dotProduct, ← finSumFinEquiv.sum_comp]
      simp only [Fintype.sum_sum_type, hmv, Equiv.symm_apply_apply, Pi.star_apply, v, mul_add,
        Finset.sum_add_distrib]
      have hu2 : ∑ i : Fin d, star (u i) * ((r : ℂ) * u i) = (r : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum, Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      have hw2 : ∑ i : Fin d, star (w i) * ((r : ℂ) * w i) = (r : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum, Finset.mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      have hin1 : ∑ i : Fin d, star (u i) * ((matrixTraceProjection S X) *ᵥ w.ofLp) i = inner ℂ u z := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [z, dotProduct, Matrix.toEuclideanLin_apply, mul_comm]
      have hin2 : ∑ i : Fin d, star (w i) * (star (matrixTraceProjection S X) *ᵥ u.ofLp) i =
          star (inner ℂ u z) := by
        rw [← hin1, star_sum]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, star_mul, star_sum,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [star_star]; ring
      rw [hu2, hw2, hin1, hin2]; ring
    rw [hsum]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.star_def, Complex.conj_re]; ring
  have hre := (Complex.nonneg_iff.mp hpos).1
  rw [hquad] at hre
  have hu_norm : ‖u‖ = ‖w‖ := by
    rw [show u = (-(‖w‖ / ‖z‖ : ℝ) : ℂ) • z from rfl, norm_smul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg w) hzpos.le),
      div_mul_cancel₀ _ hzpos.ne']
  have huz : (inner ℂ u z).re = -‖w‖ * ‖z‖ := by
    rw [show u = (-(‖w‖ / ‖z‖ : ℝ) : ℂ) • z from rfl, inner_smul_left, map_neg,
      Complex.conj_ofReal, neg_mul, Complex.neg_re, Complex.re_ofReal_mul,
      show (inner ℂ z z).re = ‖z‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) z]
    field_simp [hzpos.ne']
  rw [hu_norm, huz] at hre
  have hwpos : 0 < ‖w‖ := by
    by_contra h0
    have hw0 : w = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg w))
    exact hw (by simp [hw0])
  change ‖z‖ ≤ r * ‖w‖
  nlinarith

end TraceProj
end PosPartAndExpect

/-! ## Block Pinching, Unitary Pinching Energy, Orthogonal Corners & Rectangles, Block Columns -/

section BlockStructures
variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

noncomputable def matrixBlockPinch (E : μ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ i, E i * X * E i

theorem matrixBlockPinch_idempotent (E : μ → Matrix ι ι ℂ)
    (hE : ∀ i, IsStarProjection (E i)) (horth : ∀ i j, i ≠ j → E i * E j = 0)
    (X : Matrix ι ι ℂ) : matrixBlockPinch E (matrixBlockPinch E X) = matrixBlockPinch E X := by
  unfold matrixBlockPinch
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (E i) (E i), (hE i).isIdempotentElem.eq]
  · intro j _ hji
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (E i) (E j), horth i j hji.symm, Matrix.zero_mul]
  · intro hi; exact absurd (mem_univ i) hi

theorem matrixBlockPinch_trace_pairing (r : Nat) (E : μ → Matrix ι ι ℂ) (X Y : Matrix ι ι ℂ) :
    matrixTraceReal r (matrixBlockPinch E X * Y) = matrixTraceReal r (X * matrixBlockPinch E Y) := by
  simp only [matrixBlockPinch, Finset.sum_mul, Finset.mul_sum, matrixTraceReal_sum]
  refine sum_congr rfl fun i _ => ?_
  calc matrixTraceReal r (E i * X * E i * Y)
      = matrixTraceReal r (E i * (X * E i * Y)) := by simp only [Matrix.mul_assoc]
    _ = matrixTraceReal r ((X * E i * Y) * E i) := matrixTraceReal_mul_comm r _ _
    _ = matrixTraceReal r (X * (E i * Y * E i)) := by simp only [Matrix.mul_assoc]

theorem matrixUnitary_compression_gram_le (U : Matrix.unitaryGroup ι ℂ) {q : Matrix ι ι ℂ}
    (hq : IsStarProjection q) : (q * U.val * q)ᴴ * (q * U.val * q) ≤ q := by
  have h1 : (q * U.val * q)ᴴ * (q * U.val * q) = q * (U.valᴴ * q * U.val) * q := by
    simp only [Matrix.conjTranspose_mul, hq.isSelfAdjoint.isHermitian.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc q q, hq.isIdempotentElem.eq]
  rw [h1]
  have h2 : U.valᴴ * q * U.val ≤ 1 := by
    have h := star_left_conjugate_le_conjugate hq.le_one U.val
    rw [Matrix.mul_one, Unitary.coe_star_mul_self] at h
    exact h
  have h3 := star_left_conjugate_le_conjugate h2 q
  simpa [Matrix.star_eq_conjTranspose, hq.isSelfAdjoint.isHermitian.eq, hq.isIdempotentElem.eq] using h3

theorem rectHSNorm_unitary_bad_corner_le (r : Nat) (U : Matrix.unitaryGroup ι ℂ)
    {q : Matrix ι ι ℂ} (hq : IsStarProjection q) :
    rectHSNorm r (q - q * U.val * q) ^ 2 ≤ 4 * matrixTraceReal r q := by
  have h1 := rectHSNorm_sub_sq_le r q (q * U.val * q)
  have h2 : rectHSNorm r q ^ 2 = matrixTraceReal r q := by
    rw [← matrixTraceReal_gram, hq.isSelfAdjoint.isHermitian.eq, hq.isIdempotentElem.eq]
  have h3 : rectHSNorm r (q * U.val * q) ^ 2 ≤ matrixTraceReal r q := by
    rw [← matrixTraceReal_gram]
    exact matrixTraceReal_mono r (matrixUnitary_compression_gram_le U hq)
  linarith

theorem rectHSNorm_unitary_pinching_defect_sum (r : Nat) (E : μ → Matrix ι ι ℂ)
    (hE : ∀ i, IsStarProjection (E i)) (horth : Pairwise (fun i j => E i * E j = 0))
    (hsum : ∑ i, E i = 1) (U : Matrix.unitaryGroup ι ℂ) :
    rectHSNorm r (U.val - matrixBlockPinch E U.val) ^ 2 =
      ∑ i, matrixTraceReal r (E i - (E i * U.val * E i)ᴴ * (E i * U.val * E i)) := by
  have hPstar : (matrixBlockPinch E U.val)ᴴ = matrixBlockPinch E U.valᴴ := by
    simp only [matrixBlockPinch, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      (hE _).isSelfAdjoint.isHermitian.eq, Matrix.mul_assoc]
  have hcross : matrixTraceReal r (U.valᴴ * matrixBlockPinch E U.val) =
      matrixTraceReal r ((matrixBlockPinch E U.val)ᴴ * matrixBlockPinch E U.val) := by
    rw [hPstar, matrixBlockPinch_trace_pairing r E U.valᴴ (matrixBlockPinch E U.val),
      matrixBlockPinch_idempotent E hE (fun i j hij => horth hij)]
  rw [rectHSNorm_sub_sq, hcross,
    show U.valᴴ * U.val = 1 from Unitary.coe_star_mul_self U, ← hsum, matrixTraceReal_sum]
  have hgram : matrixTraceReal r ((matrixBlockPinch E U.val)ᴴ * matrixBlockPinch E U.val) =
      ∑ i, matrixTraceReal r ((E i * U.val * E i)ᴴ * (E i * U.val * E i)) := by
    rw [matrixBlockPinch, Matrix.conjTranspose_sum, Finset.sum_mul, matrixTraceReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, matrixTraceReal_sum, Finset.sum_eq_single i]
    · intro j _ hji
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hE i).isSelfAdjoint.isHermitian.eq]
      have h0 : E i * (E j * U.val * E j) = 0 := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, horth hji.symm, Matrix.zero_mul, Matrix.zero_mul]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, h0, Matrix.mul_zero, Matrix.mul_zero, matrixTraceReal_zero]
    · intro hi; exact absurd (mem_univ i) hi
  rw [hgram]
  simp only [matrixTraceReal_sub, Finset.sum_sub_distrib]
  ring

theorem rectHSNorm_unitary_pinching_commutator_sum (r : Nat) (E : μ → Matrix ι ι ℂ)
    (hE : ∀ i, IsStarProjection (E i)) (horth : Pairwise (fun i j => E i * E j = 0))
    (hsum : ∑ i, E i = 1) (U : Matrix.unitaryGroup ι ℂ) :
    (∑ i, rectHSNorm r (U.val * E i - E i * U.val) ^ 2) =
      2 * rectHSNorm r (U.val - matrixBlockPinch E U.val) ^ 2 := by
  rw [rectHSNorm_unitary_pinching_defect_sum r E hE horth hsum U, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [rectHSNorm_sub_sq]
  have h1 : matrixTraceReal r ((U.val * E i)ᴴ * (U.val * E i)) = matrixTraceReal r (E i) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ U.val,
      show U.valᴴ * U.val = 1 from Unitary.coe_star_mul_self U, Matrix.one_mul,
      (hE i).isSelfAdjoint.isHermitian.eq, (hE i).isIdempotentElem.eq]
  have h2 : matrixTraceReal r ((E i * U.val)ᴴ * (E i * U.val)) = matrixTraceReal r (E i) := by
    rw [Matrix.conjTranspose_mul, matrixTraceReal_mul_comm, Matrix.mul_assoc (E i),
      ← Matrix.mul_assoc U.val U.valᴴ, show U.val * U.valᴴ = 1 from Unitary.coe_mul_star_self U,
      Matrix.one_mul, (hE i).isSelfAdjoint.isHermitian.eq, (hE i).isIdempotentElem.eq]
  have h3 : matrixTraceReal r ((U.val * E i)ᴴ * (E i * U.val)) =
      matrixTraceReal r ((E i * U.val * E i)ᴴ * (E i * U.val * E i)) := by
    calc matrixTraceReal r ((U.val * E i)ᴴ * (E i * U.val))
        = matrixTraceReal r (E i * U.valᴴ * E i * U.val) := by
          rw [Matrix.conjTranspose_mul, (hE i).isSelfAdjoint.isHermitian.eq]; simp only [Matrix.mul_assoc]
      _ = matrixTraceReal r ((E i * E i) * U.valᴴ * (E i * E i) * U.val) := by
          rw [(hE i).isIdempotentElem.eq]
      _ = matrixTraceReal r (E i * (E i * U.valᴴ * E i * E i * U.val)) := by simp only [Matrix.mul_assoc]
      _ = matrixTraceReal r ((E i * U.valᴴ * E i * E i * U.val) * E i) := matrixTraceReal_mul_comm r _ _
      _ = matrixTraceReal r ((E i * U.val * E i)ᴴ * (E i * U.val * E i)) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (hE i).isSelfAdjoint.isHermitian.eq]
          simp only [Matrix.mul_assoc]
  rw [h1, h2, h3, matrixTraceReal_sub]; ring

theorem matrixCorner_cross_mul {E F X Y : Matrix ι ι ℂ}
    (hX : X * E = X) (hY : F * Y = Y) (hEF : E * F = 0) : X * Y = 0 := by
  rw [← hX, ← hY, Matrix.mul_assoc, ← Matrix.mul_assoc E F, hEF, zero_mul, mul_zero]

theorem matrixCorner_gram_support {q X : Matrix ι ι ℂ} (hq : IsStarProjection q)
    (hi : Xᴴ * X = q) (hf : X * Xᴴ = q) : q * X = X ∧ X * q = X := by
  have hXq : X * q = X := by
    have := matrixPartialIsometry_mul_initial (W := X) (by rwa [hi])
    rwa [hi] at this
  have hqX : q * X = X := by
    have h1 := matrixPartialIsometry_mul_initial (W := Xᴴ) (by rwa [Matrix.conjTranspose_conjTranspose, hf])
    have := congrArg Matrix.conjTranspose h1
    simpa [Matrix.conjTranspose_mul, hf, hq.isSelfAdjoint.isHermitian.eq] using this
  exact ⟨hqX, hXq⟩

theorem matrixCorner_sum_block_left (E X : μ → Matrix ι ι ℂ)
    (horth : Pairwise (fun i j => E i * E j = 0)) (hleft : ∀ i, E i * X i = X i) (j : μ) :
    E j * (∑ i, X i) = X j := by
  rw [Finset.mul_sum, Finset.sum_eq_single j]
  · exact hleft j
  · intro i _ hij
    rw [← hleft i, ← Matrix.mul_assoc, horth hij.symm, zero_mul]
  · intro hj; exact absurd (mem_univ j) hj

theorem matrixCorner_sum_block_right (E X : μ → Matrix ι ι ℂ)
    (horth : Pairwise (fun i j => E i * E j = 0)) (hright : ∀ i, X i * E i = X i) (j : μ) :
    (∑ i, X i) * E j = X j := by
  rw [Finset.sum_mul, Finset.sum_eq_single j]
  · exact hright j
  · intro i _ hij
    rw [← hright i, Matrix.mul_assoc, horth hij, mul_zero]
  · intro hj; exact absurd (mem_univ j) hj

theorem matrixCorner_sum_gram (E X : μ → Matrix ι ι ℂ)
    (hE : ∀ i, IsStarProjection (E i)) (horth : Pairwise (fun i j => E i * E j = 0))
    (hleft : ∀ i, E i * X i = X i) :
    (∑ i, X i)ᴴ * (∑ i, X i) = ∑ i, (X i)ᴴ * X i := by
  rw [Matrix.conjTranspose_sum, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · intro j _ hji
    have hXiE : (X i)ᴴ * E i = (X i)ᴴ := by
      have := congrArg Matrix.conjTranspose (hleft i)
      simpa [Matrix.conjTranspose_mul, (hE i).isSelfAdjoint.isHermitian.eq] using this
    exact matrixCorner_cross_mul hXiE (hleft j) (horth hji.symm)
  · intro hi; exact absurd (mem_univ i) hi

theorem matrixCorner_sum_mem_unitary (E X : μ → Matrix ι ι ℂ)
    (hE : ∀ i, IsStarProjection (E i)) (horth : Pairwise (fun i j => E i * E j = 0))
    (hsum : ∑ i, E i = 1) (hi : ∀ i, (X i)ᴴ * X i = E i) (hf : ∀ i, X i * (X i)ᴴ = E i) :
    (∑ i, X i) ∈ Matrix.unitaryGroup ι ℂ := by
  have hsupp : ∀ i, E i * X i = X i ∧ X i * E i = X i := fun i =>
    matrixCorner_gram_support (hE i) (hi i) (hf i)
  refine ⟨?_, ?_⟩
  · show (∑ i, X i)ᴴ * (∑ i, X i) = 1
    rw [matrixCorner_sum_gram E X hE horth (fun i => (hsupp i).1)]
    simp_rw [hi]; exact hsum
  · show (∑ i, X i) * (∑ i, X i)ᴴ = 1
    have hXstar : ∀ i, E i * (X i)ᴴ = (X i)ᴴ := fun i => by
      have := congrArg Matrix.conjTranspose (hsupp i).2
      simpa [Matrix.conjTranspose_mul, (hE i).isSelfAdjoint.isHermitian.eq] using this
    have hgram := matrixCorner_sum_gram E (fun i => (X i)ᴴ) hE horth hXstar
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_conjTranspose] at hgram
    rw [Matrix.conjTranspose_sum, hgram]; simp_rw [hf]; exact hsum

theorem rectHSNorm_orthogonal_sum_sq (r : Nat) (X : μ → Matrix ι ι ℂ)
    (horth : Pairwise (fun i j => (X i)ᴴ * X j = 0)) :
    rectHSNorm r (∑ i, X i) ^ 2 = ∑ i, rectHSNorm r (X i) ^ 2 := by
  rw [← matrixTraceReal_gram, Matrix.conjTranspose_sum, Finset.sum_mul, matrixTraceReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, matrixTraceReal_sum, Finset.sum_eq_single i]
  · exact matrixTraceReal_gram r (X i)
  · intro j _ hji; rw [horth hji.symm, matrixTraceReal_zero]
  · intro hi; exact absurd (mem_univ i) hi

theorem matrixContraction_gram_le_support {d : Nat} (Q X : CMatrix d)
    (hQ : IsStarProjection Q) (hr : X * Q = X) (hn : matrixOpNorm X ≤ 1) :
    star X * X ≤ Q := by
  open scoped MIPStar.Connes.AltPort.CPCompat Matrix.Norms.L2Operator in
  have h1 : star X * X ≤ 1 := by
    have hle : star X * X ≤ algebraMap ℝ (CMatrix d) (‖X‖ ^ 2) :=
      CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := X)
    rw [Algebra.algebraMap_eq_smul_one] at hle
    have hX1 : ‖X‖ ≤ 1 := hn
    have hsq : ‖X‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg X]
    exact hle.trans (by simpa using smul_le_smul_of_nonneg_right hsq (zero_le_one : (0 : CMatrix d) ≤ 1))
  have hconj := star_left_conjugate_le_conjugate h1 Q
  rw [hQ.isSelfAdjoint.star_eq, mul_one, hQ.isIdempotentElem.eq] at hconj
  have hQstar : Q * star X = star X := by
    have := congrArg star hr
    rwa [star_mul, hQ.isSelfAdjoint.star_eq] at this
  have hlhs : Q * (star X * X) * Q = star X * X := by
    rw [← Matrix.mul_assoc, hQstar, Matrix.mul_assoc, hr]
  rwa [hlhs] at hconj

theorem matrixOrthogonalRectangles_sum_contraction {d : Nat} (P Q X : μ → CMatrix d)
    (hP : ∀ i, IsStarProjection (P i)) (hQ : ∀ i, IsStarProjection (Q i))
    (horthP : Pairwise (fun i j => P i * P j = 0))
    (horthQ : Pairwise (fun i j => Q i * Q j = 0))
    (hl : ∀ i, P i * X i = X i) (hr : ∀ i, X i * Q i = X i)
    (hn : ∀ i, matrixOpNorm (X i) ≤ 1) : matrixOpNorm (∑ i, X i) ≤ 1 := by
  open scoped MIPStar.Connes.AltPort.CPCompat Matrix.Norms.L2Operator in
  have hgram : star (∑ i, X i) * (∑ i, X i) = ∑ i, star (X i) * X i :=
    matrixCorner_sum_gram P X hP horthP hl
  have hle : star (∑ i, X i) * (∑ i, X i) ≤ 1 := by
    rw [hgram]
    calc (∑ i, star (X i) * X i)
        ≤ ∑ i, Q i := sum_le_sum fun i _ => matrixContraction_gram_le_support (Q i) (X i) (hQ i) (hr i) (hn i)
      _ ≤ 1 := (matrixProjection_sum Q hQ horthQ).le_one
  have hnorm : ‖star (∑ i, X i) * (∑ i, X i)‖ ≤ 1 := by
    have := CStarAlgebra.norm_le_norm_of_nonneg_of_le (star_mul_self_nonneg _) hle
    exact this.trans matrixOpNorm_one_le
  rw [CStarRing.norm_star_mul_self, ← sq] at hnorm
  change ‖∑ i, X i‖ ≤ 1
  nlinarith [norm_nonneg (∑ i, X i)]

theorem matrixOrthogonalRectangles_sum_hsNorm_sq {d : Nat} (P X : μ → CMatrix d)
    (hP : ∀ i, IsStarProjection (P i)) (horthP : Pairwise (fun i j => P i * P j = 0))
    (hl : ∀ i, P i * X i = X i) : hsNorm (∑ i, X i) ^ 2 = ∑ i, hsNorm (X i) ^ 2 := by
  apply rectHSNorm_orthogonal_sum_sq d X
  intro i j hij
  have hXiP : (X i)ᴴ * P i = (X i)ᴴ := by
    have := congrArg Matrix.conjTranspose (hl i)
    simpa [Matrix.conjTranspose_mul, (hP i).isSelfAdjoint.isHermitian.eq] using this
  exact matrixCorner_cross_mul hXiP (hl j) (horthP hij)

/-! ### Block Columns -/

def matrixBlockColumn {κ : μ → Type*} (A : ∀ i, Matrix (κ i) ι ℂ) : Matrix (Σ i, κ i) ι ℂ :=
  fun p j => A p.1 p.2 j

theorem matrixBlockColumn_gram {κ : μ → Type*} [∀ i, Fintype (κ i)]
    (A : ∀ i, Matrix (κ i) ι ℂ) :
    (matrixBlockColumn A)ᴴ * matrixBlockColumn A = ∑ i, (A i)ᴴ * A i := by
  ext a b
  simp [matrixBlockColumn, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Fintype.sum_sigma]

noncomputable def matrixBlockLabel {κ : μ → Type*} [∀ i, DecidableEq (κ i)] (i : μ) :
    Matrix (Σ j, κ j) (Σ j, κ j) ℂ :=
  Matrix.diagonal (fun p => if p.1 = i then (1 : ℂ) else 0)

theorem matrixBlockLabel_projection {κ : μ → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (i : μ) : IsStarProjection (matrixBlockLabel (κ := κ) i) := by
  refine ⟨?_, ?_⟩
  · show matrixBlockLabel i * matrixBlockLabel i = matrixBlockLabel i
    rw [matrixBlockLabel, Matrix.diagonal_mul_diagonal]
    congr 1; ext p; by_cases hp : p.1 = i <;> simp [hp]
  · show star (matrixBlockLabel i) = matrixBlockLabel i
    rw [matrixBlockLabel, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1; ext p; by_cases hp : p.1 = i <;> simp [hp]

theorem matrixBlockLabel_orthogonal {κ : μ → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {i j : μ} (hij : i ≠ j) :
    matrixBlockLabel (κ := κ) i * matrixBlockLabel (κ := κ) j = 0 := by
  rw [matrixBlockLabel, matrixBlockLabel, Matrix.diagonal_mul_diagonal]
  ext p q
  by_cases hpq : p = q
  · subst hpq
    by_cases hpi : p.1 = i
    · have hpj : p.1 ≠ j := hpi ▸ hij
      simp [hpi, hpj, hij]
    · simp [hpi]
  · simp [hpq]

theorem matrixBlockLabel_sum {κ : μ → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] :
    ∑ i, matrixBlockLabel (κ := κ) i = 1 := by
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp [matrixBlockLabel, Matrix.sum_apply]
  · simp [matrixBlockLabel, Matrix.sum_apply, hpq]

noncomputable def matrixBlockUnitary {κ : μ → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (V : ∀ i, Matrix.unitaryGroup (κ i) ℂ) : Matrix.unitaryGroup (Σ i, κ i) ℂ := by
  let M : Matrix (Σ i, κ i) (Σ i, κ i) ℂ := fun p q =>
    if h : p.1 = q.1 then (V p.1).val p.2 (h ▸ q.2) else 0
  refine ⟨M, ?_, ?_⟩
  · ext p q
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fintype.sum_sigma, M]
    by_cases h1 : p.1 = q.1
    · rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩; dsimp at h1; subst h1
      rw [Finset.sum_eq_single i]
      · have hU := congrFun (congrFun (Unitary.coe_star_mul_self (V i)) a) b
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hU
      · intro k _ hki; simp [hki]
      · intro hi; exact absurd (mem_univ i) hi
    · rw [if_neg (fun h => h1 (congrArg Sigma.fst h))]
      apply Finset.sum_eq_zero; intro k _
      apply Finset.sum_eq_zero; intro c _
      by_cases hki : k = p.1
      · have hkj : k ≠ q.1 := hki ▸ h1
        simp [hki, hkj, h1]
      · simp [hki]
  · ext p q
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fintype.sum_sigma, M]
    by_cases h1 : p.1 = q.1
    · rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩; dsimp at h1; subst h1
      rw [Finset.sum_eq_single i]
      · have hU := congrFun (congrFun (Unitary.coe_mul_star_self (V i)) a) b
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hU
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact absurd (mem_univ i) hi
    · rw [if_neg (fun h => h1 (congrArg Sigma.fst h))]
      apply Finset.sum_eq_zero; intro k _
      apply Finset.sum_eq_zero; intro c _
      by_cases hki : p.1 = k
      · have hkj : q.1 ≠ k := fun h => h1 (hki.trans h.symm)
        simp [hki, hkj]
      · simp [hki]

theorem matrixIntertwiningEnergy_blockColumn {h : Nat} {κ : μ → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (r : Nat) (U : Fin h → Matrix.unitaryGroup ι ℂ)
    (V : Fin h → ∀ i, Matrix.unitaryGroup (κ i) ℂ) (A : ∀ i, Matrix (κ i) ι ℂ) :
    matrixIntertwiningEnergy r U (fun j => matrixBlockUnitary (V j)) (matrixBlockColumn A) =
      ∑ i, matrixIntertwiningEnergy r U (fun j => V j i) (A i) := by
  have hmul : ∀ j : Fin h,
      (matrixBlockUnitary (V j)).val * matrixBlockColumn A - matrixBlockColumn A * (U j).val =
        matrixBlockColumn (fun i => (V j i).val * A i - A i * (U j).val) := by
    intro j; ext ⟨i, a⟩ b
    simp only [Matrix.sub_apply, Matrix.mul_apply, matrixBlockColumn, matrixBlockUnitary,
      Fintype.sum_sigma]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (mem_univ i) hi
  have hcol_sq : ∀ B : ∀ i, Matrix (κ i) ι ℂ,
      rectHSNorm r (matrixBlockColumn B) ^ 2 = ∑ i, rectHSNorm r (B i) ^ 2 := by
    intro B
    rw [rectHSNorm_sq, Fintype.sum_sigma, Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [rectHSNorm_sq]; rfl
  simp only [matrixIntertwiningEnergy, hmul, hcol_sq]
  rw [Finset.sum_comm, Finset.mul_sum]

end BlockStructures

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
