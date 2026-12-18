module

public import Support.Pairings
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Trace and rank of projections -/

@[expose] public section

namespace MIPStar.Connes.MatrixKit
open Finset
open scoped Matrix MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Compression to the complement of `Q` annihilates any projection below `Q`. -/
theorem projection_le_iff_mul_eq_left {P Q : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) : P ≤ Q ↔ P * Q = P := by
  refine ⟨fun h ↦ ?_, fun h ↦ sub_nonneg.mp (hP.sub_of_mul_eq_left hQ h).nonneg⟩
  have hle := star_left_conjugate_le_conjugate h (1 - Q)
  rw [mul_assoc _ Q, hQ.mul_one_sub_self, mul_zero] at hle
  have hzero : star (P * (1 - Q)) * (P * (1 - Q)) = 0 := by
    rw [star_mul, hP.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc _ P P, hP.isIdempotentElem.eq]
    exact le_antisymm hle (star_left_conjugate_nonneg hP.nonneg _)
  have heq := Matrix.conjTranspose_mul_self_eq_zero.mp hzero
  rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at heq

theorem projection_le_iff_mul_eq_right {P Q : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) : P ≤ Q ↔ Q * P = P := by
  rw [projection_le_iff_mul_eq_left hP hQ]
  exact ⟨fun h ↦ by simpa only [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq]
                        using congrArg star h,
    fun h ↦ by simpa only [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq]
                   using congrArg star h⟩

theorem matrixProjection_eigenvalues_mem {P : Matrix ι ι ℂ} (hP : IsStarProjection P) (i : ι) :
    hP.isSelfAdjoint.isHermitian.eigenvalues i = 0 ∨
    hP.isSelfAdjoint.isHermitian.eigenvalues i = 1 :=
  hP.isIdempotentElem.spectrum_subset ℝ
    (hP.isSelfAdjoint.isHermitian.eigenvalues_mem_spectrum_real i)

theorem matrix_rank_eq_nonzero_eigenvalue_card {A : Matrix ι ι ℂ} (hA : Matrix.IsHermitian A) :
    A.rank = (univ.filter (fun i => hA.eigenvalues i ≠ 0)).card := by
  rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]

theorem matrix_rank_eq_nonzero_eigenvalue_sum {A : Matrix ι ι ℂ} (hA : Matrix.IsHermitian A) :
    (A.rank : ℝ) = ∑ i, if hA.eigenvalues i = 0 then (0 : ℝ) else 1 := by
  rw [matrix_rank_eq_nonzero_eigenvalue_card hA, ← Finset.sum_boole]
  simp only [ne_eq, ite_not]

/-- The unnormalized complex trace of an orthogonal projection counts its
nonzero eigenvalues, including in dimension zero. -/
theorem matrixProjection_trace {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    P.trace = (P.rank : ℂ) := by
  have h := hP.isSelfAdjoint.isHermitian
  rw [h.trace_eq_sum_eigenvalues, ← Complex.ofReal_natCast,
    matrix_rank_eq_nonzero_eigenvalue_sum h, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases matrixProjection_eigenvalues_mem hP i with hi | hi <;>
    simp [show h.eigenvalues i = _ from hi]

theorem matrixTraceReal_projection_rank (r : Nat) {P : Matrix ι ι ℂ} (hP : IsStarProjection P) :
    matrixTraceReal r P = (P.rank : ℝ) / (r : ℝ) := by
  rw [matrixTraceReal, matrixProjection_trace hP, Complex.natCast_re]

theorem matrixProjection_trace_eq_rank {d : Nat} {P : CMatrix d} (hP : IsStarProjection P) :
    (normalizedTrace P).re = (P.rank : ℝ) / (d : ℝ) := by
  rw [normalizedTrace_re, matrixProjection_trace hP, Complex.natCast_re]

theorem matrixProjection_rank_trace_mono {d : Nat} {P Q : CMatrix d}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hrank : P.rank ≤ Q.rank) :
    (normalizedTrace P).re ≤ (normalizedTrace Q).re := by
  rw [matrixProjection_trace_eq_rank hP, matrixProjection_trace_eq_rank hQ]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hrank) (Nat.cast_nonneg _)

theorem matrixProjection_trace_re_pos {d : Nat} [NeZero d] {P : CMatrix d}
    (hP : IsStarProjection P) (hne : P ≠ 0) : 0 < (normalizedTrace P).re := by
  rw [normalizedTrace_re]
  exact matrixTraceReal_projection_pos (NeZero.pos d) hP hne

theorem matrixSubprojection_rank_le {d : Nat} {P Q : CMatrix d}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P ≤ Q) : P.rank ≤ Q.rank := by
  have h := Matrix.rank_mul_le_left Q P
  rwa [(projection_le_iff_mul_eq_right hP hQ).mp hPQ] at h

theorem matrixProjection_rank_sub_add {P Q : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hle : Q ≤ P) :
    (P - Q).rank + Q.rank = P.rank := by
  have hd := hQ.sub_of_mul_eq_left hP ((projection_le_iff_mul_eq_left hQ hP).mp hle)
  have ht := congrArg Matrix.trace (sub_add_cancel P Q)
  rw [Matrix.trace_add, matrixProjection_trace hd, matrixProjection_trace hQ,
    matrixProjection_trace hP] at ht
  exact_mod_cast ht

theorem matrixProjection_eq_of_le_rank_eq {P Q : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P ≤ Q) (hr : P.rank = Q.rank) :
    P = Q := by
  have hd := hP.sub_of_mul_eq_right hQ ((projection_le_iff_mul_eq_right hP hQ).mp hPQ)
  have ht := matrixProjection_rank_sub_add hQ hP hPQ
  have hr0 : (Q - P).rank = 0 := by omega
  suffices h : Q - P = 0 from (sub_eq_zero.mp h).symm
  apply (matrixTraceReal_projection_eq_zero_iff Nat.one_pos hd).mp
  rw [matrixTraceReal_projection_rank 1 hd, hr0, Nat.cast_zero, zero_div]

theorem matrixProjection_subprojections_orthogonal {P Q E F : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hE : IsStarProjection E) (hF : IsStarProjection F)
    (hPE : P ≤ E) (hQF : Q ≤ F) (hEF : E * F = 0) : P * Q = 0 := by
  have left := (projection_le_iff_mul_eq_left hP hE).mp hPE
  have right := (projection_le_iff_mul_eq_right hQ hF).mp hQF
  rw [← left, ← right, ← mul_assoc, mul_assoc P E, hEF, mul_zero, zero_mul]

/-- The decidable equality instance keeps the existing square matrix API. -/
theorem matrixProjection_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Type*} [Fintype μ] (P : μ → Matrix ι ι ℂ)
    (hP : ∀ i, IsStarProjection (P i)) (horth : Pairwise (fun i j => P i * P j = 0)) :
    IsStarProjection (∑ i, P i) := by
  refine isStarProjection_iff'.mpr ⟨?_, ?_⟩
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem j (mem_univ _)
      (fun i _ hi ↦ horth hi), (hP j).isIdempotentElem.eq]
  · simp only [star_sum, fun i ↦ (hP i).isSelfAdjoint.star_eq]

theorem matrixProjection_sum_rank {μ : Type*} [Fintype μ] (P : μ → Matrix ι ι ℂ)
    (hP : ∀ i, IsStarProjection (P i)) (horth : Pairwise (fun i j => P i * P j = 0)) :
    (∑ i, P i).rank = ∑ i, (P i).rank := by
  have t := matrixProjection_trace (matrixProjection_sum P hP horth)
  rw [Matrix.trace_sum] at t
  simp only [fun i ↦ matrixProjection_trace (hP i)] at t
  exact_mod_cast t.symm

noncomputable def matrixBasisProjection (U : Matrix.unitaryGroup ι ℂ) (S : Finset ι) :
    Matrix ι ι ℂ :=
  U.val * Matrix.diagonal (fun i => if i ∈ S then (1 : ℂ) else 0) * star U.val

theorem matrixBasisProjection_isStarProjection (U : Matrix.unitaryGroup ι ℂ) (S : Finset ι) :
    IsStarProjection (matrixBasisProjection U S) := by
  let d (i : ι) : ℂ := if i ∈ S then 1 else 0
  let φ := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U
  change IsStarProjection (φ (Matrix.diagonal d))
  apply isStarProjection_iff'.mpr
  constructor
  · rw [← map_mul, Matrix.diagonal_mul_diagonal]
    congr 2
    funext i
    by_cases h : i ∈ S <;> simp [d, h]
  · rw [← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 2
    funext i
    by_cases h : i ∈ S <;> simp [d, h]

theorem matrixBasisProjection_rank (U : Matrix.unitaryGroup ι ℂ) (S : Finset ι) :
    (matrixBasisProjection U S).rank = S.card := by
  have h := matrixProjection_trace (matrixBasisProjection_isStarProjection U S)
  unfold matrixBasisProjection at h
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, U.property.1, Matrix.one_mul, Matrix.trace_diagonal,
    Finset.sum_boole] at h
  have hf : univ.filter (fun i ↦ i ∈ S) = S := by ext; simp
  rw [hf] at h
  exact Nat.cast_injective (R := ℂ) h.symm

/-- Select an arbitrary number of nonzero eigendirections of a projection. -/
theorem exists_matrixSubprojection_rank {P : Matrix ι ι ℂ} (hP : IsStarProjection P)
    (n : ℕ) (hn : n ≤ P.rank) :
    ∃ E : Matrix ι ι ℂ, IsStarProjection E ∧ E ≤ P ∧ E.rank = n := by
  let h := hP.isSelfAdjoint.isHermitian
  let U := h.eigenvectorUnitary
  rw [matrix_rank_eq_nonzero_eigenvalue_card h] at hn
  obtain ⟨S, hs, hc⟩ := Finset.exists_subset_card_eq hn
  have hE := matrixBasisProjection_isStarProjection U S
  refine ⟨_, hE, (projection_le_iff_mul_eq_left hE hP).mpr ?_,
    (matrixBasisProjection_rank U S).trans hc⟩
  let φ := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U
  let d (i : ι) : ℂ := if i ∈ S then 1 else 0
  change φ (Matrix.diagonal d) * P = φ (Matrix.diagonal d)
  rw [h.spectral_theorem, ← map_mul, Matrix.diagonal_mul_diagonal]
  congr 2
  funext i
  by_cases hi : i ∈ S
  · have he := (matrixProjection_eigenvalues_mem hP i).resolve_left (mem_filter.mp (hs hi)).2
    simp [d, hi, show h.eigenvalues i = 1 from he]
  · simp [d, hi]

theorem exists_matrixProjection_intermediate_rank {P Q : Matrix ι ι ℂ}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hPQ : P ≤ Q)
    (n : Nat) (hPn : P.rank ≤ n) (hnQ : n ≤ Q.rank) :
    ∃ R : Matrix ι ι ℂ, IsStarProjection R ∧ P ≤ R ∧ R ≤ Q ∧ R.rank = n := by
  have hsub := (projection_le_iff_mul_eq_left hP hQ).mp hPQ
  have hdiff := hP.sub_of_mul_eq_left hQ hsub
  have hd := matrixProjection_rank_sub_add hQ hP hPQ
  obtain ⟨E, hE, he, hr⟩ := exists_matrixSubprojection_rank hdiff (n - P.rank) (by omega)
  have hpe : P * E = 0 := by
    rw [← (projection_le_iff_mul_eq_right hE hdiff).mp he, ← mul_assoc, mul_sub, hsub,
      hP.isIdempotentElem.eq, sub_self, zero_mul]
  have hep : E * P = 0 := by
    simpa only [star_mul, hP.isSelfAdjoint.star_eq, hE.isSelfAdjoint.star_eq, star_zero]
      using congrArg star hpe
  have hsum : IsStarProjection (P + E) := by
    refine ⟨?_, hP.isSelfAdjoint.add hE.isSelfAdjoint⟩
    show (P + E) * (P + E) = P + E
    rw [add_mul, mul_add, mul_add, hP.isIdempotentElem.eq, hE.isIdempotentElem.eq, hpe, hep,
      add_zero, zero_add]
  have hp := le_add_of_nonneg_right (a := P) hE.nonneg
  refine ⟨_, hsum, hp, ?_, ?_⟩
  · rwa [add_comm, ← le_sub_iff_add_le]
  · have hrank := matrixProjection_rank_sub_add hsum hP hp
    rw [add_sub_cancel_left] at hrank
    omega

/-! ## Rank bounds for nontrivial subprojections -/

theorem matrixProjection_rank_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsStarProjection P) (hne : P ≠ 0) : 0 < P.rank := by
  have ht := matrixTraceReal_projection_pos Nat.one_pos hP hne
  rw [matrixTraceReal_projection_rank _ hP, Nat.cast_one, div_one] at ht
  exact_mod_cast ht

theorem matrixProjection_trace_le_half_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (hr : 0 < r) {P Q : Matrix ι ι ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    matrixTraceReal r P ≤ matrixTraceReal r Q / 2 ↔ 2 * P.rank ≤ Q.rank := by
  rw [matrixTraceReal_projection_rank r hP, matrixTraceReal_projection_rank r hQ, le_div_iff₀
    (by norm_num : (0 : ℝ) < 2), div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hr : (0 : ℝ) < r), mul_comm]
  norm_cast

theorem matrixProjection_rank_sub_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hle : Q ≤ P) (hne : Q ≠ 0) : (P - Q).rank < P.rank := by
  have h := matrixProjection_rank_sub_add hP hQ hle
  exact (Nat.lt_add_of_pos_right (matrixProjection_rank_pos hQ hne)).trans_eq h

end MIPStar.Connes.MatrixKit
