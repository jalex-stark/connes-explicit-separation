module

public import LeanMipstar.QInfo.PartialTrace

@[expose] public section
/-!
# The trace norm

For a square complex matrix `A` we write `|A| = CFC.abs A = √(Aᴴ A)` (mathlib's continuous
functional calculus) and define the trace norm `‖A‖₁ = Tr |A|` (`traceNorm A`, a real number).
BVY (line 483) define `‖A‖₁ = Tr √(A Aᴴ)`; the two agree (`traceNorm_eq_trace_sqrt`).
The operator norm used throughout is mathlib's `L2` operator norm on matrices
(`open scoped Matrix.Norms.L2Operator`).

## Main results

* `exists_unitary_mul_abs`: polar decomposition `A = U |A|`.
* `norm_trace_mul_le`: `|Tr(A M)| ≤ ‖A‖₁ ‖M‖`.
* `traceNorm_isGreatest_unitary`, `traceNorm_isGreatest_contraction`: variational formulas.
* `traceNorm_add_le`, `traceNorm_smul`, `traceNorm_eq_zero_iff`: `‖·‖₁` is a norm.
* `traceNorm_traceB_le`, `traceNorm_traceA_le`: monotonicity under partial trace.
* `traceNorm_isometry_conj`: invariance under isometries.
-/

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false
set_option linter.unusedSimpArgs false

noncomputable section

namespace MIPStar.QInfo

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `|A| = √(Aᴴ A)` in the eigenbasis of `Aᴴ A`. -/
lemma abs_eq_spectral (A : Matrix n n ℂ) :
    CFC.abs A = (isHermitian_conjTranspose_mul_self A).eigenvectorUnitary.1 *
      diagonal (fun j => ((√((isHermitian_conjTranspose_mul_self A).eigenvalues j) : ℝ) : ℂ)) *
      ((isHermitian_conjTranspose_mul_self A).eigenvectorUnitary.1)ᴴ := by
  rw [CFC.abs, star_eq_conjTranspose,
    CFC.sqrt_eq_real_sqrt _ (posSemidef_conjTranspose_mul_self A).nonneg,
    cfcₙ_eq_cfc, (isHermitian_conjTranspose_mul_self A).cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  rfl

/-- **Polar decomposition** of a square complex matrix: `A = U |A|` with `U` unitary and
`|A| = √(Aᴴ A)`. -/
theorem exists_unitary_mul_abs (A : Matrix n n ℂ) :
    ∃ U ∈ unitary (Matrix n n ℂ), A = U * CFC.abs A := by
  set h := isHermitian_conjTranspose_mul_self A
  set W : Matrix n n ℂ := h.eigenvectorUnitary.1 with hWdef
  set μ := h.eigenvalues
  have hWu : W ∈ unitary (Matrix n n ℂ) := h.eigenvectorUnitary.2
  have hW : Wᴴ * W = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hWu
  have hW' : W * Wᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hWu
  have hμ : ∀ j, 0 ≤ μ j := eigenvalues_conjTranspose_mul_self_nonneg A
  have hspec : Aᴴ * A = W * diagonal (fun j => (μ j : ℂ)) * Wᴴ := by
    have := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this.trans (by rw [star_eq_conjTranspose]; rfl)
  set B := A * W with hBdef
  have hB : Bᴴ * B = diagonal (fun j => (μ j : ℂ)) := by
    calc Bᴴ * B = Wᴴ * (Aᴴ * A) * W := by
          simp only [B, conjTranspose_mul, Matrix.mul_assoc]
      _ = diagonal (fun j => (μ j : ℂ)) := by
          rw [hspec]
          simp only [← Matrix.mul_assoc, hW, Matrix.one_mul]
          rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have hcol : ∀ j k, ∑ i, star (B i j) * B i k = if j = k then (μ j : ℂ) else 0 := by
    intro j k
    have := congrFun (congrFun hB j) k
    simpa [Matrix.mul_apply, diagonal_apply] using this
  have hzero : ∀ j, μ j = 0 → ∀ i, B i j = 0 := by
    intro j hj i
    have h1 := hcol j j
    simp only [ite_true, hj, Complex.ofReal_zero] at h1
    have h2 : ∑ i, (Complex.normSq (B i j) : ℂ) = 0 := by
      rw [← h1]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.normSq_eq_conj_mul_self]; rfl
    have h3 : ∑ i, Complex.normSq (B i j) = 0 := by exact_mod_cast h2
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)] at h3
    exact Complex.normSq_eq_zero.1 (h3 i (Finset.mem_univ _))
  let v : n → EuclideanSpace ℂ n := fun j =>
    WithLp.toLp 2 (fun i => (((√(μ j))⁻¹ : ℝ) : ℂ) * B i j)
  let s : Set n := {j | μ j ≠ 0}
  have hv : Orthonormal ℂ (s.restrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j, hj⟩ ⟨k, hk⟩
    simp only [Set.restrict_apply, v, EuclideanSpace.inner_toLp_toLp, dotProduct,
      Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal, Subtype.mk.injEq]
    have : ∀ i, (((√(μ k))⁻¹ : ℝ) : ℂ) * B i k * ((((√(μ j))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (B i j))
        = (((√(μ j))⁻¹ : ℝ) : ℂ) * (((√(μ k))⁻¹ : ℝ) : ℂ) * (star (B i j) * B i k) := by
      intro i; rw [Complex.star_def]; ring
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, hcol]
    split_ifs with hjk
    · subst hjk
      have hμj : 0 < μ j := lt_of_le_of_ne (hμ j) (Ne.symm hj)
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      norm_cast
      rw [← mul_inv, Real.mul_self_sqrt hμj.le, inv_mul_cancel₀ hμj.ne']
    · simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let V : Matrix n n ℂ := Matrix.of fun i j => (b j) i
  have hV : V ∈ unitary (Matrix n n ℂ) := by
    rw [← Matrix.unitaryGroup, mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext j k
    have := (orthonormal_iff_ite.1 b.orthonormal) j k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simp only [Matrix.mul_apply, conjTranspose_apply, V, of_apply, Matrix.one_apply]
    rw [← this, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have hBV : B = V * diagonal (fun j => ((√(μ j) : ℝ) : ℂ)) := by
    ext i j
    rw [mul_diagonal]
    simp only [V, of_apply]
    by_cases hj : μ j = 0
    · rw [hzero j hj i, hj, Real.sqrt_zero, Complex.ofReal_zero, mul_zero]
    · rw [hb j hj]
      have hμj : 0 < μ j := lt_of_le_of_ne (hμ j) (Ne.symm hj)
      simp only [v]
      rw [mul_comm, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity),
        Complex.ofReal_one, one_mul]
  refine ⟨V * Wᴴ, Submonoid.mul_mem _ hV ?_, ?_⟩
  · simpa [star_eq_conjTranspose] using Unitary.star_mem hWu
  · rw [abs_eq_spectral]
    change A = V * Wᴴ * (W * _ * Wᴴ)
    calc A = B * Wᴴ := by rw [hBdef, Matrix.mul_assoc, hW', Matrix.mul_one]
      _ = _ := by
        rw [hBV]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul]


/-- The trace norm `‖A‖₁ = Tr |A| = Tr √(Aᴴ A)`. -/
def traceNorm (A : Matrix n n ℂ) : ℝ := (CFC.abs A).trace.re

lemma abs_posSemidef (A : Matrix n n ℂ) : (CFC.abs A).PosSemidef :=
  (CFC.abs_nonneg A).posSemidef

lemma ofReal_re_of_nonneg {z : ℂ} (hz : 0 ≤ z) : ((z.re : ℝ) : ℂ) = z := by
  apply Complex.ext <;> simp [(Complex.nonneg_iff.1 hz).2]

lemma PosSemidef.ofReal_trace_re {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    ((P.trace.re : ℝ) : ℂ) = P.trace := ofReal_re_of_nonneg hP.trace_nonneg

lemma PosSemidef.trace_re_nonneg {P : Matrix n n ℂ} (hP : P.PosSemidef) : 0 ≤ P.trace.re :=
  (Complex.nonneg_iff.1 hP.trace_nonneg).1

/-- `Tr |A|` is the real number `‖A‖₁`. -/
lemma trace_abs (A : Matrix n n ℂ) : (CFC.abs A).trace = (traceNorm A : ℂ) :=
  (PosSemidef.ofReal_trace_re (abs_posSemidef A)).symm

lemma traceNorm_nonneg (A : Matrix n n ℂ) : 0 ≤ traceNorm A :=
  PosSemidef.trace_re_nonneg (abs_posSemidef A)

/-- The trace norm of a positive semidefinite matrix is its trace. -/
lemma traceNorm_of_posSemidef {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    (traceNorm P : ℂ) = P.trace := by
  rw [← trace_abs, CFC.abs_of_nonneg P hP.nonneg]

/-- A unitary matrix has operator norm at most `1`. -/
lemma norm_le_one_of_mem_unitary {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) :
    ‖U‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial (Matrix n n ℂ) with h | h
  · rw [Subsingleton.elim U 0, norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary hU).le

/-- A diagonal entry is bounded by the operator norm. -/
lemma norm_apply_self_le (X : Matrix n n ℂ) (i : n) : ‖X i i‖ ≤ ‖X‖ := by
  have h1 := l2_opNorm_mulVec X (EuclideanSpace.single i 1)
  rw [EuclideanSpace.norm_single, norm_one, mul_one] at h1
  refine le_trans ?_ h1
  refine le_of_eq_of_le ?_ (PiLp.norm_apply_le _ i)
  congr 1
  simp [mulVec, dotProduct, Pi.single_apply, -EuclideanSpace.toLp_single]

/-- For `P ⪰ 0`, `|Tr(P M)| ≤ Tr(P) ‖M‖`. -/
theorem PosSemidef.norm_trace_mul_le {P : Matrix n n ℂ} (hP : P.PosSemidef)
    (M : Matrix n n ℂ) : ‖(P * M).trace‖ ≤ P.trace.re * ‖M‖ := by
  set W : Matrix n n ℂ := hP.1.eigenvectorUnitary.1
  have hWu : W ∈ unitary (Matrix n n ℂ) := hP.1.eigenvectorUnitary.2
  have hspec : P = W * diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) * star W := by
    have := hP.1.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at this
  have htr : (P * M).trace = ∑ i, (hP.1.eigenvalues i : ℂ) * (star W * M * W) i i := by
    rw [show (P * M).trace = (W * diagonal (RCLike.ofReal ∘ hP.1.eigenvalues) * star W * M).trace
      by rw [← hspec]]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc]
    simp only [trace, diag, mul_diagonal, Function.comp_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]; rfl
  have hX : ‖star W * M * W‖ ≤ ‖M‖ := by
    calc ‖star W * M * W‖ ≤ ‖star W‖ * ‖M‖ * ‖W‖ := by
          refine (norm_mul_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ 1 * ‖M‖ * 1 := by
          gcongr
          · exact norm_le_one_of_mem_unitary (Unitary.star_mem hWu)
          · exact norm_le_one_of_mem_unitary hWu
      _ = ‖M‖ := by ring
  have htrP : P.trace.re = ∑ i, hP.1.eigenvalues i := by
    rw [hP.1.trace_eq_sum_eigenvalues]; simp
  rw [htr, htrP, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP.eigenvalues_nonneg i)]
  exact mul_le_mul_of_nonneg_left ((norm_apply_self_le _ i).trans hX) (hP.eigenvalues_nonneg i)

/-- **Hölder's inequality** for the trace norm and the operator norm: `|Tr(A M)| ≤ ‖A‖₁ ‖M‖`. -/
theorem norm_trace_mul_le (A M : Matrix n n ℂ) : ‖(A * M).trace‖ ≤ traceNorm A * ‖M‖ := by
  obtain ⟨U, hU, hA⟩ := exists_unitary_mul_abs A
  have h1 : (A * M).trace = (CFC.abs A * (M * U)).trace := by
    conv_lhs => rw [hA]
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  rw [h1]
  refine (PosSemidef.norm_trace_mul_le (abs_posSemidef A) _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (traceNorm_nonneg A)
  calc ‖M * U‖ ≤ ‖M‖ * ‖U‖ := norm_mul_le _ _
    _ ≤ ‖M‖ * 1 := by gcongr; exact norm_le_one_of_mem_unitary hU
    _ = ‖M‖ := mul_one _

lemma norm_trace_mul_unitary_le (A : Matrix n n ℂ) {U : Matrix n n ℂ}
    (hU : U ∈ unitary (Matrix n n ℂ)) : ‖(A * U).trace‖ ≤ traceNorm A :=
  by
  have h := mul_le_mul_of_nonneg_left (norm_le_one_of_mem_unitary hU) (traceNorm_nonneg A)
  rw [mul_one] at h
  exact (norm_trace_mul_le A U).trans h

/-- The supremum in the variational formula is attained at a unitary: `Tr(A U) = ‖A‖₁`. -/
theorem exists_unitary_trace_mul_eq (A : Matrix n n ℂ) :
    ∃ U ∈ unitary (Matrix n n ℂ), (A * U).trace = traceNorm A := by
  obtain ⟨U, hU, hA⟩ := exists_unitary_mul_abs A
  refine ⟨star U, Unitary.star_mem hU, ?_⟩
  rw [← trace_abs]
  conv_lhs => rw [hA]
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Unitary.star_mul_self_of_mem hU,
    Matrix.mul_one]

/-- **Variational formula** over unitaries: `‖A‖₁ = max_U |Tr(A U)|`. -/
theorem traceNorm_isGreatest_unitary (A : Matrix n n ℂ) :
    IsGreatest {r | ∃ U ∈ unitary (Matrix n n ℂ), r = ‖(A * U).trace‖} (traceNorm A) := by
  obtain ⟨U, hU, h⟩ := exists_unitary_trace_mul_eq A
  refine ⟨⟨U, hU, ?_⟩, ?_⟩
  · rw [h, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg A)]
  · rintro r ⟨V, hV, rfl⟩
    exact norm_trace_mul_unitary_le A hV

/-- **Variational formula** over contractions: `‖A‖₁ = max_{‖M‖ ≤ 1} |Tr(A M)|`. -/
theorem traceNorm_isGreatest_contraction (A : Matrix n n ℂ) :
    IsGreatest {r | ∃ M : Matrix n n ℂ, ‖M‖ ≤ 1 ∧ r = ‖(A * M).trace‖} (traceNorm A) := by
  obtain ⟨U, hU, h⟩ := exists_unitary_trace_mul_eq A
  refine ⟨⟨U, norm_le_one_of_mem_unitary hU, ?_⟩, ?_⟩
  · rw [h, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg A)]
  · rintro r ⟨M, hM, rfl⟩
    exact (norm_trace_mul_le A M).trans
      (by simpa using mul_le_mul_of_nonneg_left hM (traceNorm_nonneg A))

/-! ### Norm axioms -/

/-- Triangle inequality for the trace norm. -/
theorem traceNorm_add_le (A B : Matrix n n ℂ) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  obtain ⟨U, hU, h⟩ := exists_unitary_trace_mul_eq (A + B)
  have : traceNorm (A + B) = ‖(A * U).trace + (B * U).trace‖ := by
    rw [← trace_add, ← Matrix.add_mul, h, Complex.norm_real,
      Real.norm_of_nonneg (traceNorm_nonneg _)]
  rw [this]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_trace_mul_unitary_le A hU) (norm_trace_mul_unitary_le B hU))

@[simp] lemma traceNorm_zero : traceNorm (0 : Matrix n n ℂ) = 0 := by
  simp [traceNorm, CFC.abs_zero]

@[simp] lemma traceNorm_neg (A : Matrix n n ℂ) : traceNorm (-A) = traceNorm A := by
  simp [traceNorm, CFC.abs_neg]

lemma traceNorm_sub_comm (A B : Matrix n n ℂ) : traceNorm (A - B) = traceNorm (B - A) := by
  rw [← neg_sub, traceNorm_neg]

/-- Homogeneity of the trace norm. -/
theorem traceNorm_smul (c : ℂ) (A : Matrix n n ℂ) : traceNorm (c • A) = ‖c‖ * traceNorm A := by
  simp only [traceNorm, CFC.abs_smul, trace_smul]
  simp [Complex.real_smul]

/-- The trace norm vanishes only at `0`. -/
theorem traceNorm_eq_zero_iff {A : Matrix n n ℂ} : traceNorm A = 0 ↔ A = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ traceNorm_zero⟩
  have h1 : (CFC.abs A).trace = 0 := by rw [trace_abs, h, Complex.ofReal_zero]
  rw [(abs_posSemidef A).trace_eq_zero_iff] at h1
  exact CFC.abs_eq_zero_iff.1 h1

lemma traceNorm_sub_le (A B C : Matrix n n ℂ) :
    traceNorm (A - C) ≤ traceNorm (A - B) + traceNorm (B - C) := by
  simpa using traceNorm_add_le (A - B) (B - C)

/-- `‖Aᴴ‖₁ = ‖A‖₁`. -/
theorem traceNorm_conjTranspose (A : Matrix n n ℂ) : traceNorm Aᴴ = traceNorm A := by
  have key : ∀ X : Matrix n n ℂ, traceNorm Xᴴ ≤ traceNorm X := by
    intro X
    obtain ⟨U, hU, h⟩ := exists_unitary_trace_mul_eq Xᴴ
    have : traceNorm Xᴴ = ‖(X * star U).trace‖ := by
      rw [← norm_star, ← trace_conjTranspose, conjTranspose_mul, star_eq_conjTranspose,
        conjTranspose_conjTranspose, trace_mul_comm, h, Complex.norm_real,
        Real.norm_of_nonneg (traceNorm_nonneg _)]
    rw [this]
    exact norm_trace_mul_unitary_le X (Unitary.star_mem hU)
  exact le_antisymm (key A) (by simpa using key Aᴴ)

/-- BVY's definition (line 483): `‖A‖₁ = Tr √(A Aᴴ)`. -/
theorem traceNorm_eq_trace_sqrt (A : Matrix n n ℂ) :
    (traceNorm A : ℂ) = (CFC.sqrt (A * Aᴴ)).trace := by
  rw [← traceNorm_conjTranspose, ← trace_abs, CFC.abs, star_eq_conjTranspose,
    conjTranspose_conjTranspose]

/-- Trace distance `½ ‖ρ - σ‖₁`. -/
def traceDist (ρ σ : Matrix n n ℂ) : ℝ := traceNorm (ρ - σ) / 2

lemma traceDist_comm (ρ σ : Matrix n n ℂ) : traceDist ρ σ = traceDist σ ρ := by
  rw [traceDist, traceDist, traceNorm_sub_comm]

lemma traceDist_triangle (ρ σ τ : Matrix n n ℂ) :
    traceDist ρ τ ≤ traceDist ρ σ + traceDist σ τ := by
  simp only [traceDist]; linarith [traceNorm_sub_le ρ σ τ]

/-! ### Isometries and partial traces -/

/-- **Isometric invariance**: if `Vᴴ V = 1` and `Wᴴ W = 1`, then `‖V A Wᴴ‖₁ = ‖A‖₁`. -/
theorem traceNorm_isometry_conj {m : Type*} [Fintype m] [DecidableEq m]
    {V W : Matrix m n ℂ} (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (A : Matrix n n ℂ) :
    traceNorm (V * A * Wᴴ) = traceNorm A := by
  have habs : CFC.abs (V * A * Wᴴ) = W * CFC.abs A * Wᴴ := by
    rw [CFC.abs]
    refine CFC.sqrt_unique ?_ ((abs_posSemidef A).mul_mul_conjTranspose_same W).nonneg
    rw [star_eq_conjTranspose]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul, ← Matrix.mul_assoc (CFC.abs A),
      CFC.abs_mul_abs, star_eq_conjTranspose, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  rw [traceNorm, traceNorm, habs, trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]

/-- Unitary invariance: `‖U A V‖₁ = ‖A‖₁` for unitaries `U`, `V`. -/
theorem traceNorm_unitary_mul_mul {U V : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ))
    (hV : V ∈ unitary (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    traceNorm (U * A * V) = traceNorm A := by
  have h := traceNorm_isometry_conj (V := U) (W := Vᴴ)
    (by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU)
    (by simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hV) A
  rwa [conjTranspose_conjTranspose] at h

variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- **Monotonicity of the trace norm under the partial trace** over `B`. -/
theorem traceNorm_traceB_le (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceNorm (traceB ρ) ≤ traceNorm ρ := by
  obtain ⟨U, hU, h⟩ := exists_unitary_trace_mul_eq (traceB ρ)
  have hU1 : U ⊗ₖ (1 : Matrix ιB ιB ℂ) ∈ unitary (Matrix (ιA × ιB) (ιA × ιB) ℂ) :=
    Matrix.kronecker_mem_unitary hU (one_mem _)
  have : (traceNorm (traceB ρ) : ℂ) = (ρ * (U ⊗ₖ (1 : Matrix ιB ιB ℂ))).trace := by
    rw [← h, trace_mul_comm, ← trace_kronecker_one_mul, trace_mul_comm]
  have h2 := norm_trace_mul_unitary_le ρ hU1
  rwa [← this, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg _)] at h2

/-- **Monotonicity of the trace norm under the partial trace** over `A`. -/
theorem traceNorm_traceA_le (ρ : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceNorm (traceA ρ) ≤ traceNorm ρ := by
  obtain ⟨U, hU, h⟩ := exists_unitary_trace_mul_eq (traceA ρ)
  have hU1 : (1 : Matrix ιA ιA ℂ) ⊗ₖ U ∈ unitary (Matrix (ιA × ιB) (ιA × ιB) ℂ) :=
    Matrix.kronecker_mem_unitary (one_mem _) hU
  have : (traceNorm (traceA ρ) : ℂ) = (ρ * ((1 : Matrix ιA ιA ℂ) ⊗ₖ U)).trace := by
    rw [← h, trace_mul_comm, ← trace_one_kronecker_mul, trace_mul_comm]
  have h2 := norm_trace_mul_unitary_le ρ hU1
  rwa [← this, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg _)] at h2

end MIPStar.QInfo

end
