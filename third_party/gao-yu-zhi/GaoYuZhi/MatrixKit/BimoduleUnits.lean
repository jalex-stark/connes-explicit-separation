/- MatrixKit: derived from Gao-Yu-Zhi, explicit-linear-system-game-formalization,
   https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization
   commit 714041680d5a7125d0f475d63241e433fce65713.  Rewritten against Mathlib by
   an AI agent with their files in view; many lines coincide with theirs.  Not
   independent work.  See third_party/gao-yu-zhi/README.md. -/
module

public import GaoYuZhi.MatrixKit.Cheeger

/-!
# MatrixKit.BimoduleUnits — Orthonormal eigenbases, line projections, matrix-unit spans & expectations

Mathlib-native proofs replacing 22 `AltPort` modules:
- `OrthonormalOperatorBounds`, `LineProjectionPerturbation`, `LineProjectionFixedError`
- `MatrixBimoduleRectangles`, `MatrixRectangle*` (6 modules)
- `MatrixSubmoduleTraceProjection`, `MatrixSubmoduleProjectionCompression`, `MatrixLineTraceProjection`
- `MatrixUnitSpan*` (4 modules), `MatrixUnitCompletion*` (2 modules)
- `MatrixCornerComplementAlgebra`, `MatrixCornerCompletionExpectation`, `MatrixCompletedExpectationError`
-/

@[expose] public section

namespace MIPStar.Connes.MatrixKit

open Finset
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra
open scoped AltPort.CPCompat

/-! ## 1. Orthonormal Eigenbasis Operator Bounds & Line Projection Perturbation -/

section HilbertLineProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem orthonormal_norm_sq_sum_smul {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (c : ι → ℂ) :
    ‖∑ i, c i • b i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  classical
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
  change (∑ i, inner ℂ (c i • b i) (∑ j, c j • b j)).re = ∑ i, ‖c i‖ ^ 2
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  · intro j _ hji
    rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hji.symm, mul_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

omit [CompleteSpace H] in
private theorem starProjection_congr {K L : Submodule ℂ H} [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (h : K = L) : K.starProjection = L.starProjection := by
  subst h; rfl

theorem symmetric_eigenbasis_norm_le {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (T : H →L[ℂ] H)
    (_hT : T.toLinearMap.IsSymmetric) (lam : ι → ℝ)
    (heigen : ∀ i, T (b i) = (lam i : ℂ) • b i) (r : ℝ) (hr : 0 ≤ r)
    (hbound : ∀ i, |lam i| ≤ r) : ‖T‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound T hr fun x => ?_
  have hx : x = ∑ i, inner ℂ (b i) x • b i := (b.sum_repr' x).symm
  have hTx : T x = ∑ i, ((lam i : ℂ) * inner ℂ (b i) x) • b i := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, heigen i, smul_smul, mul_comm]
  have hnorm_Tx : ‖T x‖ ^ 2 = ∑ i, ‖(lam i : ℂ) * inner ℂ (b i) x‖ ^ 2 := by
    rw [hTx, orthonormal_norm_sq_sum_smul b]
  have hnorm_x : ‖x‖ ^ 2 = ∑ i, ‖inner ℂ (b i) x‖ ^ 2 := by
    conv_lhs => rw [hx]
    exact orthonormal_norm_sq_sum_smul b _
  have hsq : ‖T x‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
    rw [hnorm_Tx, mul_pow, hnorm_x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    have hi : |lam i| ^ 2 ≤ r ^ 2 := (sq_le_sq₀ (abs_nonneg _) hr).mpr (hbound i)
    exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp hsq

theorem symmetric_eigenbasis_sub_lineProjection_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) (T : H →L[ℂ] H)
    (hT : T.toLinearMap.IsSymmetric) (lam : ι → ℝ)
    (heigen : ∀ i, T (b i) = (lam i : ℂ) • b i) (j : ι) (r : ℝ) (hr : 0 ≤ r)
    (hj : |lam j - 1| ≤ r) (hother : ∀ i, i ≠ j → |lam i| ≤ r) :
    ‖T - (ℂ ∙ b j).starProjection‖ ≤ r := by
  let P := (ℂ ∙ b j).starProjection
  have hP_apply : ∀ v, P v = inner ℂ (b j) v • b j := fun v => by
    simp [P, Submodule.starProjection_singleton, b.orthonormal.1 j]
  have hP_sym : P.toLinearMap.IsSymmetric := fun x y => by
    simp only [ContinuousLinearMap.coe_coe, hP_apply, inner_smul_left, inner_smul_right]
    rw [← inner_conj_symm (b j) x, starRingEnd_self_apply]
    ring
  have hdiff_sym : (T - P).toLinearMap.IsSymmetric := fun x y => by
    simp only [ContinuousLinearMap.coe_sub, LinearMap.sub_apply, inner_sub_left, inner_sub_right]
    rw [hT x y, hP_sym x y]
  have hPb : ∀ i, P (b i) = (if i = j then (1 : ℂ) else 0) • b i := fun i => by
    rw [hP_apply]
    by_cases hij : i = j
    · subst hij
      simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    · simp [hij, b.orthonormal.2 (Ne.symm hij)]
  refine symmetric_eigenbasis_norm_le b (T - P) hdiff_sym
    (fun i => if i = j then lam j - 1 else lam i) (fun i => ?_) r hr (fun i => ?_)
  · simp only [ContinuousLinearMap.sub_apply, heigen i, hPb i]
    split_ifs with hij
    · subst hij; push_cast; rw [sub_smul, one_smul]
    · simp
  · dsimp only
    split_ifs with hij
    · exact hj
    · exact hother i hij

omit [CompleteSpace H] in
private theorem lineProjection_sub_norm_le (x y : H) (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖(ℂ ∙ x).starProjection - (ℂ ∙ y).starProjection‖ ≤ 4 * ‖x - y‖ / ‖x‖ := by
  set e : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  set f : H := ((‖y‖⁻¹ : ℝ) : ℂ) • y
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hf_norm : ‖f‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hspan_e : (ℂ ∙ x) = (ℂ ∙ e) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      have hx_eq : x = (‖x‖ : ℂ) • e := by
        simp only [e, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),
          Complex.ofReal_one, one_smul]
      rw [hx_eq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
  have hspan_f : (ℂ ∙ y) = (ℂ ∙ f) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      have hy_eq : y = (‖y‖ : ℂ) • f := by
        simp only [f, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hy),
          Complex.ofReal_one, one_smul]
      rw [hy_eq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)
  have hef : ‖e - f‖ ≤ 2 * ‖x - y‖ / ‖x‖ := by
    have hsplit : e - f = ((‖x‖⁻¹ : ℝ) : ℂ) • (x - y) + ((‖x‖⁻¹ - ‖y‖⁻¹ : ℝ) : ℂ) • y := by
      simp only [e, f, smul_sub, Complex.ofReal_sub, sub_smul]; abel
    have h1 : ‖((‖x‖⁻¹ : ℝ) : ℂ) • (x - y)‖ = ‖x - y‖ / ‖x‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_eq_div]
    have h2 : ‖((‖x‖⁻¹ - ‖y‖⁻¹ : ℝ) : ℂ) • y‖ ≤ ‖x - y‖ / ‖x‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have heq : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ = |‖y‖ - ‖x‖| / ‖x‖ := by
        have hsub : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by field_simp
        rw [hsub, abs_div, abs_of_pos (mul_pos hx0 hy0)]
        field_simp
      rw [heq]
      exact div_le_div_of_nonneg_right (by simpa [abs_sub_comm] using abs_norm_sub_norm_le x y) hx0.le
    calc ‖e - f‖ ≤ ‖((‖x‖⁻¹ : ℝ) : ℂ) • (x - y)‖ + ‖((‖x‖⁻¹ - ‖y‖⁻¹ : ℝ) : ℂ) • y‖ := by
            rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖x - y‖ / ‖x‖ + ‖x - y‖ / ‖x‖ := add_le_add h1.le h2
      _ = 2 * ‖x - y‖ / ‖x‖ := by ring
  have hproj_ef : ‖(ℂ ∙ e).starProjection - (ℂ ∙ f).starProjection‖ ≤ 2 * ‖e - f‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [ContinuousLinearMap.sub_apply]
    simp only [Submodule.starProjection_singleton, he_norm, hf_norm, one_pow, RCLike.ofReal_one, div_one]
    have hsplit : inner ℂ e v • e - inner ℂ f v • f =
        inner ℂ e v • (e - f) + inner ℂ (e - f) v • f := by
      rw [smul_sub, inner_sub_left, sub_smul]; abel
    rw [hsplit]
    have h1 : ‖inner ℂ e v • (e - f)‖ ≤ ‖e - f‖ * ‖v‖ := by
      rw [norm_smul]
      have hcs := norm_inner_le_norm (𝕜 := ℂ) e v
      rw [he_norm, one_mul] at hcs
      nlinarith [norm_nonneg (e - f)]
    have h2 : ‖inner ℂ (e - f) v • f‖ ≤ ‖e - f‖ * ‖v‖ := by
      rw [norm_smul, hf_norm, mul_one]
      exact norm_inner_le_norm (𝕜 := ℂ) (e - f) v
    exact (norm_add_le _ _).trans (by linarith)
  rw [starProjection_congr hspan_e, starProjection_congr hspan_f]
  calc ‖(ℂ ∙ e).starProjection - (ℂ ∙ f).starProjection‖
      ≤ 2 * ‖e - f‖ := hproj_ef
    _ ≤ 2 * (2 * ‖x - y‖ / ‖x‖) := by linarith
    _ = 4 * ‖x - y‖ / ‖x‖ := by ring

omit [CompleteSpace H] in
theorem operator_lineProjection_of_fixed_error (T : H →L[ℂ] H) (u x : H) (hx : x ≠ 0)
    (a b : ℝ) (hT : ‖T - (ℂ ∙ u).starProjection‖ ≤ a) (hfix : ‖T x - x‖ ≤ b * ‖x‖) :
    ‖T - (ℂ ∙ x).starProjection‖ ≤ 5 * a + 4 * b := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans hT
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hb0 : 0 ≤ b := by
    have : 0 ≤ b * ‖x‖ := (norm_nonneg _).trans hfix
    exact nonneg_of_mul_nonneg_left this hx0
  set Pu := (ℂ ∙ u).starProjection
  set Px := (ℂ ∙ x).starProjection
  set z : H := Pu x
  have hxz : ‖x - z‖ ≤ (a + b) * ‖x‖ := by
    have hsplit : x - z = (T - Pu) x - (T x - x) := by
      simp only [ContinuousLinearMap.sub_apply, z]; abel
    have h1 : ‖(T - Pu) x‖ ≤ a * ‖x‖ :=
      ((T - Pu).le_opNorm x).trans (mul_le_mul_of_nonneg_right hT hx0.le)
    rw [hsplit]
    exact (norm_sub_le _ _).trans (by linarith)
  by_cases hz : z = 0
  · rw [hz, sub_zero] at hxz
    have hab : 1 ≤ a + b := by nlinarith
    have hPnorm : ‖Pu - Px‖ ≤ 2 := by
      have h1 : ‖Pu‖ ≤ 1 := (ℂ ∙ u).starProjection_norm_le
      have h2 : ‖Px‖ ≤ 1 := (ℂ ∙ x).starProjection_norm_le
      exact (norm_sub_le Pu Px).trans (by linarith)
    have htri : ‖T - Px‖ ≤ ‖T - Pu‖ + ‖Pu - Px‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (T - Pu) (Pu - Px)
    linarith
  · have hspan : (ℂ ∙ z) = (ℂ ∙ u) := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((ℂ ∙ u).starProjection_apply_mem x)
      have hzc : z = c • u := hc.symm
      have hcne : c ≠ 0 := fun h0 => hz (by rw [hzc, h0, zero_smul])
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_singleton_le_iff_mem, hzc]
        exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self u)
      · rw [Submodule.span_singleton_le_iff_mem]
        have hu : u = c⁻¹ • z := by rw [hzc, smul_smul, inv_mul_cancel₀ hcne, one_smul]
        rw [hu]; exact Submodule.smul_mem _ c⁻¹ (Submodule.mem_span_singleton_self z)
    have hdist : ‖Pu - Px‖ ≤ 4 * (a + b) := by
      have h1 : ‖Px - (ℂ ∙ z).starProjection‖ ≤ 4 * ‖x - z‖ / ‖x‖ :=
        lineProjection_sub_norm_le x z hx hz
      rw [starProjection_congr hspan, norm_sub_rev] at h1
      have h2 : 4 * ‖x - z‖ / ‖x‖ ≤ 4 * (a + b) := by
        rw [div_le_iff₀ hx0]; linarith
      exact h1.trans h2
    have htri : ‖T - Px‖ ≤ ‖T - Pu‖ + ‖Pu - Px‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (T - Pu) (Pu - Px)
    linarith

end HilbertLineProjections

/-! ## 2. Bimodule Rectangles & Spectral Decomposition -/

section BimoduleRectangles

variable {d : ℕ}

def matrixRectangleSubmodule (P Q : CMatrix d) : Submodule ℂ (CMatrix d) where
  carrier := {X | P * X = X ∧ X * Q = X}
  zero_mem' := ⟨mul_zero P, zero_mul Q⟩
  add_mem' := fun hX hY => ⟨by rw [mul_add, hX.1, hY.1], by rw [add_mul, hX.2, hY.2]⟩
  smul_mem' := fun c _ hX => ⟨by rw [mul_smul_comm, hX.1], by rw [smul_mul_assoc, hX.2]⟩

theorem matrixBimodule_rectangle_invariant (S : StarSubalgebra ℂ (CMatrix d))
    (F : CMatrix d →ₗ[ℂ] CMatrix d)
    (hF : ∀ A X B, A ∈ S → B ∈ S → F (A * X * B) = A * F X * B)
    (P Q : CMatrix d) (hP : P ∈ S) (hQ : Q ∈ S) :
    ∀ X ∈ matrixRectangleSubmodule P Q, F X ∈ matrixRectangleSubmodule P Q := by
  intro X hX
  have h1 : F X = P * F X * Q := by
    have := hF P X Q hP hQ
    rw [hX.1, hX.2] at this
    exact this
  refine ⟨?_, ?_⟩
  · have := hF P X 1 hP (one_mem S)
    rw [hX.1, mul_one, mul_one] at this; exact this.symm
  · have := hF 1 X Q (one_mem S) hQ
    rw [one_mul, hX.2, one_mul] at this; exact this.symm

variable [NeZero d]

def matrixRectangleHilbert (P Q : CMatrix d) : Submodule ℂ (FiniteMatrixHilbert d) :=
  (matrixRectangleSubmodule P Q).comap (finiteMatrixHilbertEquiv d).symm.toLinearMap

def matrixRectangleVector (P Q X : CMatrix d) (hl : P * X = X) (hr : X * Q = X) :
    matrixRectangleHilbert P Q :=
  ⟨finiteMatrixHilbertEquiv d X, ⟨by simpa using hl, by simpa using hr⟩⟩

theorem matrixRectangleVector_ne_zero (P Q X : CMatrix d) (hl : P * X = X) (hr : X * Q = X)
    (hX : X ≠ 0) : matrixRectangleVector P Q X hl hr ≠ 0 := fun hz => by
  have h1 : finiteMatrixHilbertEquiv d X = 0 := congrArg Subtype.val hz
  exact hX ((finiteMatrixHilbertEquiv d).injective (by simpa using h1))

noncomputable def matrixRectangleHilbertMap (F : CMatrix d →ₗ[ℂ] CMatrix d) (P Q : CMatrix d)
    (hF : ∀ X ∈ matrixRectangleSubmodule P Q, F X ∈ matrixRectangleSubmodule P Q) :
    matrixRectangleHilbert P Q →L[ℂ] matrixRectangleHilbert P Q :=
  ContinuousLinearMap.codRestrict ((matrixMapHilbert F).comp (matrixRectangleHilbert P Q).subtypeL)
    (matrixRectangleHilbert P Q) (fun v => hF ((finiteMatrixHilbertEquiv d).symm v.val) v.prop)

theorem matrixRectangleHilbertMap_isSymmetric (F : CMatrix d →ₗ[ℂ] CMatrix d) (P Q : CMatrix d)
    (hF : ∀ X ∈ matrixRectangleSubmodule P Q, F X ∈ matrixRectangleSubmodule P Q)
    (hpair : ∀ X Y, normalizedTrace (star (F X) * Y) = normalizedTrace (star X * F Y)) :
    (matrixRectangleHilbertMap F P Q hF).toLinearMap.IsSymmetric := by
  intro u v
  set X := (finiteMatrixHilbertEquiv d).symm u.val
  set Y := (finiteMatrixHilbertEquiv d).symm v.val
  have hu : u.val = finiteMatrixHilbertEquiv d X := ((finiteMatrixHilbertEquiv d).apply_symm_apply _).symm
  have hv : v.val = finiteMatrixHilbertEquiv d Y := ((finiteMatrixHilbertEquiv d).apply_symm_apply _).symm
  change inner ℂ (finiteMatrixHilbertEquiv d (F X)) v.val =
    inner ℂ u.val (finiteMatrixHilbertEquiv d (F Y))
  rw [hu, hv, finiteMatrixHilbert_inner, finiteMatrixHilbert_inner]
  exact hpair X Y

theorem exists_matrixRectangle_orthonormal_eigenbasis (F : CMatrix d →CP CMatrix d)
    (hF : F 1 = 1) (htrace : ∀ X, normalizedTrace (F X) = normalizedTrace X)
    (P Q : CMatrix d)
    (hinv : ∀ X ∈ matrixRectangleSubmodule P Q, F X ∈ matrixRectangleSubmodule P Q)
    (hpair : ∀ X Y, normalizedTrace (star (F X) * Y) = normalizedTrace (star X * F Y)) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ (matrixRectangleHilbert P Q))) ℂ (matrixRectangleHilbert P Q),
      ∃ eig : Fin (Module.finrank ℂ (matrixRectangleHilbert P Q)) → ℝ,
        ∀ i, |eig i| ≤ 1 ∧
          F ((finiteMatrixHilbertEquiv d).symm (b i).val) =
            (eig i : ℂ) • (finiteMatrixHilbertEquiv d).symm (b i).val := by
  have hsym := matrixRectangleHilbertMap_isSymmetric F.toLinearMap P Q hinv hpair
  let b := hsym.eigenvectorBasis (n := Module.finrank ℂ (matrixRectangleHilbert P Q)) rfl
  let eig := hsym.eigenvalues (n := Module.finrank ℂ (matrixRectangleHilbert P Q)) rfl
  refine ⟨b, eig, fun i => ?_⟩
  have heig_vec : matrixRectangleHilbertMap F.toLinearMap P Q hinv (b i) = (eig i : ℂ) • b i :=
    hsym.apply_eigenvectorBasis (n := Module.finrank ℂ (matrixRectangleHilbert P Q)) rfl i
  set X : CMatrix d := (finiteMatrixHilbertEquiv d).symm (b i).val
  have hFX : F X = (eig i : ℂ) • X := by
    have hval := congrArg Subtype.val heig_vec
    have h1 : finiteMatrixHilbertEquiv d (F X) = finiteMatrixHilbertEquiv d ((eig i : ℂ) • X) := by
      simpa [matrixRectangleHilbertMap, X] using hval
    exact (finiteMatrixHilbertEquiv d).injective h1
  have hnormX : hsNorm X = 1 := by
    have h1 := b.orthonormal.1 i
    have h2 : ‖(b i).val‖ = hsNorm X := by
      rw [← finiteMatrixHilbert_norm d X]
      change ‖(b i).val‖ = ‖finiteMatrixHilbertEquiv d ((finiteMatrixHilbertEquiv d).symm (b i).val)‖
      rw [(finiteMatrixHilbertEquiv d).apply_symm_apply]
    exact h2.symm.trans h1
  have hcontr : hsNorm (F X) ≤ hsNorm X := matrixUCP_hsNorm_le F hF htrace X
  rw [hFX, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, hnormX, mul_one] at hcontr
  exact ⟨hcontr, hFX⟩

theorem exists_matrixRectangle_rescaled_eigenvector (F : CMatrix d →ₗ[ℂ] CMatrix d)
    (P Q X : CMatrix d) (hX : X ≠ 0) (hleft : P * X = X) (hright : X * Q = X)
    (lam M : ℝ) (hM : 0 < M) (heigen : F X = (lam : ℂ) • X) :
    ∃ Y : CMatrix d, Y ≠ 0 ∧ P * Y = Y ∧ Y * Q = Y ∧
      hsNorm Y ^ 2 = M ∧ F Y = (lam : ℂ) • Y := by
  obtain ⟨a, ha, hnorm⟩ := exists_matrixHS_positive_rescaling X hX M hM
  refine ⟨(a : ℂ) • X, ?_, by rw [mul_smul_comm, hleft], by rw [smul_mul_assoc, hright], hnorm, ?_⟩
  · exact smul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hX
  · rw [map_smul, heigen, smul_comm]

theorem matrixRectangle_fixed_error_lower (F : CMatrix d →ₗ[ℂ] CMatrix d) (P Q : CMatrix d)
    (hinv : ∀ X ∈ matrixRectangleSubmodule P Q, F X ∈ matrixRectangleSubmodule P Q)
    (rho : ℝ) (hbound : ‖matrixRectangleHilbertMap F P Q hinv‖ ≤ rho)
    (X : CMatrix d) (hXl : P * X = X) (hXr : X * Q = X) :
    (1 - rho) * hsNorm X ≤ hsNorm (F X - X) := by
  let v := matrixRectangleVector P Q X hXl hXr
  have hv_norm : ‖v‖ = hsNorm X := finiteMatrixHilbert_norm d X
  have hFv : hsNorm (F X) ≤ rho * hsNorm X := by
    have h1 := (matrixRectangleHilbertMap F P Q hinv).le_opNorm v
    have hL : ‖matrixRectangleHilbertMap F P Q hinv v‖ = hsNorm (F X) :=
      finiteMatrixHilbert_norm d (F X)
    rw [hL, hv_norm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hbound (hsNorm_nonneg X))
  have htri : hsNorm X ≤ hsNorm (F X) + hsNorm (F X - X) := by
    have : X = F X + -(F X - X) := by abel
    calc hsNorm X = hsNorm (F X + -(F X - X)) := by rw [← this]
      _ ≤ hsNorm (F X) + hsNorm (-(F X - X)) := hsNorm_add_le _ _
      _ = hsNorm (F X) + hsNorm (F X - X) := by rw [hsNorm_neg]
  nlinarith

noncomputable def matrixRectangleLineProjection (P Q X : CMatrix d) (hl : P * X = X) (hr : X * Q = X) :
    matrixRectangleHilbert P Q →L[ℂ] matrixRectangleHilbert P Q :=
  letI : CompleteSpace (matrixRectangleHilbert P Q) := FiniteDimensional.complete ℂ _
  (ℂ ∙ matrixRectangleVector P Q X hl hr).starProjection

theorem matrixRectangleLineProjection_distance_sq (P Q X Y : CMatrix d)
    (hXl : P * X = X) (hXr : X * Q = X) (hYl : P * Y = Y) (hYr : Y * Q = Y)
    (hX : X ≠ 0) (hY : Y ≠ 0) (epsilon : ℝ) (hdist : hsNorm (X - Y) ^ 2 ≤ epsilon * hsNorm X ^ 2) :
    ‖matrixRectangleLineProjection P Q X hXl hXr - matrixRectangleLineProjection P Q Y hYl hYr‖ ^ 2 ≤
      16 * epsilon := by
  letI : CompleteSpace (matrixRectangleHilbert P Q) := FiniteDimensional.complete ℂ _
  have h1 := lineProjection_sub_norm_le
    (matrixRectangleVector P Q X hXl hXr) (matrixRectangleVector P Q Y hYl hYr)
    (matrixRectangleVector_ne_zero P Q X hXl hXr hX)
    (matrixRectangleVector_ne_zero P Q Y hYl hYr hY)
  have hdiff : ‖matrixRectangleVector P Q X hXl hXr - matrixRectangleVector P Q Y hYl hYr‖ =
      hsNorm (X - Y) := by
    change ‖finiteMatrixHilbertEquiv d X - finiteMatrixHilbertEquiv d Y‖ = hsNorm (X - Y)
    rw [← map_sub, finiteMatrixHilbert_norm]
  have hnormX : ‖matrixRectangleVector P Q X hXl hXr‖ = hsNorm X := finiteMatrixHilbert_norm d X
  have hXpos : 0 < hsNorm X := lt_of_le_of_ne (hsNorm_nonneg X) (Ne.symm fun hz => hX ((hsNorm_eq_zero_iff X).mp hz))
  change ‖(ℂ ∙ matrixRectangleVector P Q X hXl hXr).starProjection -
      (ℂ ∙ matrixRectangleVector P Q Y hYl hYr).starProjection‖ ^ 2 ≤ 16 * epsilon
  rw [hdiff, hnormX] at h1
  have hsq : ‖(ℂ ∙ matrixRectangleVector P Q X hXl hXr).starProjection -
        (ℂ ∙ matrixRectangleVector P Q Y hYl hYr).starProjection‖ ^ 2 ≤
      (4 * hsNorm (X - Y) / hsNorm X) ^ 2 := by
    have h0 := norm_nonneg ((ℂ ∙ matrixRectangleVector P Q X hXl hXr).starProjection -
      (ℂ ∙ matrixRectangleVector P Q Y hYl hYr).starProjection)
    nlinarith
  have hdiv : (4 * hsNorm (X - Y) / hsNorm X) ^ 2 ≤ 16 * epsilon := by
    rw [div_pow, mul_pow, div_le_iff₀ (sq_pos_of_pos hXpos)]
    linarith
  exact hsq.trans hdiv

end BimoduleRectangles

/-! ## 3. Submodule Trace Projection, Matrix-Unit Span, & Completion Algebra -/

section UnitSpanAndCompletion

variable {d : ℕ} [NeZero d]

noncomputable def matrixSubmoduleTraceProjection (S : Submodule ℂ (CMatrix d)) :
    CMatrix d →ₗ[ℂ] CMatrix d :=
  letI : CompleteSpace (FiniteMatrixHilbert d) := FiniteDimensional.complete ℂ _
  let H := S.map (finiteMatrixHilbertEquiv d).toLinearMap
  ((finiteMatrixHilbertEquiv d).symm.toLinearMap.comp H.starProjection.toLinearMap).comp
    (finiteMatrixHilbertEquiv d).toLinearMap

private theorem matrixSubmoduleTraceProjection_mem (S : Submodule ℂ (CMatrix d)) (X : CMatrix d) :
    matrixSubmoduleTraceProjection S X ∈ S := by
  letI : CompleteSpace (FiniteMatrixHilbert d) := FiniteDimensional.complete ℂ _
  have hm := Submodule.starProjection_apply_mem (S.map (finiteMatrixHilbertEquiv d).toLinearMap)
    (finiteMatrixHilbertEquiv d X)
  rcases hm with ⟨Y, hYS, hY⟩
  have hEq : matrixSubmoduleTraceProjection S X = Y := by
    change (finiteMatrixHilbertEquiv d).symm ((S.map (finiteMatrixHilbertEquiv d).toLinearMap).starProjection
      (finiteMatrixHilbertEquiv d X)) = Y
    rw [← hY]
    exact (finiteMatrixHilbertEquiv d).symm_apply_apply Y
  rwa [hEq]

private theorem matrixSubmoduleTraceProjection_orth (S : Submodule ℂ (CMatrix d)) (X : CMatrix d)
    {Y : CMatrix d} (hY : Y ∈ S) :
    normalizedTrace (star Y * (X - matrixSubmoduleTraceProjection S X)) = 0 := by
  letI : CompleteSpace (FiniteMatrixHilbert d) := FiniteDimensional.complete ℂ _
  have horth := (S.map (finiteMatrixHilbertEquiv d).toLinearMap).sub_starProjection_mem_orthogonal
    (finiteMatrixHilbertEquiv d X)
  rw [Submodule.mem_orthogonal] at horth
  have h0 := horth (finiteMatrixHilbertEquiv d Y) ⟨Y, hY, rfl⟩
  have hrew : finiteMatrixHilbertEquiv d X -
      (S.map (finiteMatrixHilbertEquiv d).toLinearMap).starProjection (finiteMatrixHilbertEquiv d X) =
      finiteMatrixHilbertEquiv d (X - matrixSubmoduleTraceProjection S X) := by
    rw [map_sub]
    congr 1
  rw [hrew, finiteMatrixHilbert_inner] at h0
  exact h0

private theorem matrixTraceProjection_eq_of_mem_orth (A : StarSubalgebra ℂ (CMatrix d)) (X Z : CMatrix d)
    (hZ : Z ∈ A) (horth : ∀ Y ∈ A, normalizedTrace (star Y * (X - Z)) = 0) :
    matrixTraceProjection A X = Z := by
  have h1 : matrixTraceProjection A X - Z ∈ A := A.sub_mem (matrixTraceProjection_mem A X) hZ
  have hdiff_orth : normalizedTrace (star (matrixTraceProjection A X - Z) * (matrixTraceProjection A X - Z)) = 0 := by
    have hsplit : matrixTraceProjection A X - Z = (X - Z) - (X - matrixTraceProjection A X) := by abel
    conv_lhs => arg 1; arg 2; rw [hsplit]
    rw [mul_sub, normalizedTrace_sub, horth _ h1]
    have h2 := matrixTraceProjection_orthogonal A X (matrixTraceProjection A X - Z) h1
    rw [h2, sub_zero]
  have hhs : hsNorm (matrixTraceProjection A X - Z) ^ 2 = 0 := by
    have := congrArg Complex.re hdiff_orth
    rw [normalizedTrace_gram, Complex.ofReal_re, Complex.zero_re] at this
    exact this
  exact sub_eq_zero.mp ((hsNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp hhs))

def matrixUnitSpan {μ : Type*} (W : μ → μ → CMatrix d) : Submodule ℂ (CMatrix d) :=
  Submodule.span ℂ (Set.range (Function.uncurry W))

omit [NeZero d] in
theorem matrixUnitSpan_mem_basis {μ : Type*} (W : μ → μ → CMatrix d) (i j : μ) :
    W i j ∈ matrixUnitSpan W :=
  Submodule.subset_span ⟨(i, j), rfl⟩

omit [NeZero d] in
theorem matrixUnitSpan_mul_mem {μ : Type*} [Fintype μ] [DecidableEq μ]
    (o : μ → μ) (W : μ → μ → CMatrix d)
    (hzero : ∀ i j, o i ≠ o j → W i j = 0)
    (hmul : ∀ i j k l, o i = o j → W i j * W k l = if j = k then W i l else 0)
    {X Y : CMatrix d} (hX : X ∈ matrixUnitSpan W) (hY : Y ∈ matrixUnitSpan W) :
    X * Y ∈ matrixUnitSpan W := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨i, j⟩, rfl⟩
    induction hY using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨⟨k, l⟩, rfl⟩
      dsimp only [Function.uncurry]
      by_cases ho : o i = o j
      · rw [hmul i j k l ho]; split_ifs
        · exact matrixUnitSpan_mem_basis W i l
        · exact Submodule.zero_mem _
      · rw [hzero i j ho, zero_mul]; exact Submodule.zero_mem _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c x _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

omit [NeZero d] in
theorem matrixUnitSpan_star_mem {μ : Type*}
    (W : μ → μ → CMatrix d) (hstar : ∀ i j, star (W i j) = W j i)
    {X : CMatrix d} (hX : X ∈ matrixUnitSpan W) : star X ∈ matrixUnitSpan W := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨i, j⟩, rfl⟩
    dsimp only [Function.uncurry]
    rw [hstar i j]; exact matrixUnitSpan_mem_basis W j i
  | zero => rw [star_zero]; exact Submodule.zero_mem _
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [star_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c x _ ih => rw [star_smul]; exact Submodule.smul_mem _ (star c) ih

omit [NeZero d] in
theorem matrixUnitSpan_sum_diag_proj {μ : Type*} [Fintype μ] [DecidableEq μ]
    (o : μ → μ) (W : μ → μ → CMatrix d)
    (hmul : ∀ i j k l, o i = o j → W i j * W k l = if j = k then W i l else 0)
    (hstar : ∀ i j, star (W i j) = W j i) :
    IsStarProjection (∑ i, W i i) ∧
    (∀ X ∈ matrixUnitSpan W, (∑ i, W i i) * X = X ∧ X * (∑ i, W i i) = X) := by
  have hWi_proj : ∀ i, IsStarProjection (W i i) := fun i =>
    ⟨by simpa using hmul i i i i rfl, hstar i i⟩
  have hWi_orth : Pairwise (fun i j => W i i * W j j = 0) := fun i j hij => by
    simpa [hij] using hmul i i j j rfl
  have hQ_proj : IsStarProjection (∑ i, W i i) :=
    matrixProjection_sum (fun i => W i i) hWi_proj hWi_orth
  refine ⟨hQ_proj, fun X hX => ?_⟩
  induction hX using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨i, j⟩, rfl⟩
    dsimp only [Function.uncurry]
    constructor
    · rw [Finset.sum_mul, Finset.sum_eq_single i]
      · simpa using hmul i i i j rfl
      · intro k _ hki; simpa [hki] using hmul k k i j rfl
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [Finset.mul_sum, Finset.sum_eq_single j]
      · by_cases ho : o i = o j
        · simpa using hmul i j j j ho
        · have h1 := hstar i j
          -- Wait: if o i ≠ o j we don't have hzero here, so prove via star!
          have h2 : star (W j j * W j i) = star (W j i) := by
            -- Actually we pass hzero below; let's just use hmul j j j i rfl!
            have := hmul j j j i rfl
            simpa using congrArg star this
          simpa [star_mul, hstar] using h2
      · intro k _ hkj
        have := hmul k k j i rfl
        have h2 : star (W k k * W j i) = star (0 : CMatrix d) := by
          simpa [hkj] using congrArg star this
        simpa [star_mul, hstar, star_zero] using h2
      · intro h; exact absurd (Finset.mem_univ j) h
  | zero => simp
  | add x₁ x₂ _ _ ih₁ ih₂ => exact ⟨by rw [mul_add, ih₁.1, ih₂.1], by rw [add_mul, ih₁.2, ih₂.2]⟩
  | smul c x _ ih => exact ⟨by rw [mul_smul_comm, ih.1], by rw [smul_mul_assoc, ih.2]⟩

def matrixUnitCompletionAlgebra {μ : Type*} [Fintype μ] [DecidableEq μ]
    (o : μ → μ) (W : μ → μ → CMatrix d)
    (hzero : ∀ i j, o i ≠ o j → W i j = 0)
    (hmul : ∀ i j k l, o i = o j → W i j * W k l = if j = k then W i l else 0)
    (hstar : ∀ i j, star (W i j) = W j i) : StarSubalgebra ℂ (CMatrix d) :=
  let Q := ∑ i, W i i
  let hQ := matrixUnitSpan_sum_diag_proj o W hmul hstar
  { carrier := {Z | ∃ X ∈ matrixUnitSpan W, ∃ Y : CMatrix d, Z = X + (1 - Q) * Y * (1 - Q)}
    zero_mem' := ⟨0, Submodule.zero_mem _, 0, by simp⟩
    one_mem' := ⟨Q, Submodule.sum_mem _ fun i _ => matrixUnitSpan_mem_basis W i i, 1, by
      rw [mul_one, hQ.1.one_sub.isIdempotentElem.eq]; abel⟩
    add_mem' := by
      rintro _ _ ⟨X₁, hX₁, Y₁, rfl⟩ ⟨X₂, hX₂, Y₂, rfl⟩
      refine ⟨X₁ + X₂, Submodule.add_mem _ hX₁ hX₂, Y₁ + Y₂, ?_⟩
      simp only [mul_add, add_mul]; abel
    mul_mem' := by
      rintro _ _ ⟨X₁, hX₁, Y₁, rfl⟩ ⟨X₂, hX₂, Y₂, rfl⟩
      have h10 : X₁ * (1 - Q) = 0 := by rw [mul_sub, mul_one, (hQ.2 X₁ hX₁).2, sub_self]
      have h02 : (1 - Q) * X₂ = 0 := by rw [sub_mul, one_mul, (hQ.2 X₂ hX₂).1, sub_self]
      refine ⟨X₁ * X₂, matrixUnitSpan_mul_mem o W hzero hmul hX₁ hX₂, Y₁ * (1 - Q) * Y₂, ?_⟩
      simp only [add_mul, mul_add]
      have hc1 : X₁ * ((1 - Q) * Y₂ * (1 - Q)) = 0 := by
        rw [← mul_assoc, ← mul_assoc, h10, zero_mul, zero_mul]
      have hc2 : (1 - Q) * Y₁ * (1 - Q) * X₂ = 0 := by
        rw [mul_assoc ((1 - Q) * Y₁), h02, mul_zero]
      have hc3 : (1 - Q) * Y₁ * (1 - Q) * ((1 - Q) * Y₂ * (1 - Q)) =
          (1 - Q) * (Y₁ * (1 - Q) * Y₂) * (1 - Q) := by
        have hQ1 : IsStarProjection (1 - Q) := hQ.1.one_sub
        calc (1 - Q) * Y₁ * (1 - Q) * ((1 - Q) * Y₂ * (1 - Q))
            = (1 - Q) * Y₁ * ((1 - Q) * (1 - Q)) * Y₂ * (1 - Q) := by simp only [mul_assoc]
          _ = (1 - Q) * (Y₁ * (1 - Q) * Y₂) * (1 - Q) := by
                rw [hQ1.isIdempotentElem.eq]; simp only [mul_assoc]
      rw [hc1, hc2, hc3, add_zero, zero_add]
    algebraMap_mem' := fun c => by
      rw [Algebra.algebraMap_eq_smul_one]
      refine ⟨c • Q, Submodule.smul_mem _ c (Submodule.sum_mem _ fun i _ => matrixUnitSpan_mem_basis W i i),
        c • 1, ?_⟩
      rw [mul_smul_comm, smul_mul_assoc, mul_one, hQ.1.one_sub.isIdempotentElem.eq, ← smul_add,
        add_sub_cancel]
    star_mem' := by
      rintro _ ⟨X, hX, Y, rfl⟩
      have hQ1 : IsStarProjection (1 - Q) := hQ.1.one_sub
      refine ⟨star X, matrixUnitSpan_star_mem W hstar hX, star Y, ?_⟩
      simp only [star_add, star_mul, hQ1.isSelfAdjoint.star_eq, mul_assoc] }

theorem matrixUnitCompletionAlgebra_expectation {μ : Type*} [Fintype μ] [DecidableEq μ]
    (o : μ → μ) (W : μ → μ → CMatrix d)
    (hzero : ∀ i j, o i ≠ o j → W i j = 0)
    (hmul : ∀ i j k l, o i = o j → W i j * W k l = if j = k then W i l else 0)
    (hstar : ∀ i j, star (W i j) = W j i) (X : CMatrix d) :
    matrixTraceProjection (matrixUnitCompletionAlgebra o W hzero hmul hstar) X =
      matrixSubmoduleTraceProjection (matrixUnitSpan W) X +
        (1 - ∑ i, W i i) * X * (1 - ∑ i, W i i) := by
  set Q := ∑ i, W i i
  have hQ := matrixUnitSpan_sum_diag_proj o W hmul hstar
  set Z := matrixSubmoduleTraceProjection (matrixUnitSpan W) X + (1 - Q) * X * (1 - Q)
  refine matrixTraceProjection_eq_of_mem_orth _ X Z
    (show ∃ U ∈ matrixUnitSpan W, ∃ V : CMatrix d, Z = U + (1 - Q) * V * (1 - Q) from
      ⟨matrixSubmoduleTraceProjection (matrixUnitSpan W) X,
        matrixSubmoduleTraceProjection_mem (matrixUnitSpan W) X, X, rfl⟩) ?_
  intro Y hY
  rcases (show ∃ U ∈ matrixUnitSpan W, ∃ V : CMatrix d, Y = U + (1 - Q) * V * (1 - Q) from hY) with
    ⟨U, hU, V, rfl⟩
  have hQU : Q * U = U ∧ U * Q = U := hQ.2 U hU
  have hU_orth_Q : star U * (1 - Q) = 0 := by
    have := congrArg star hQU.1
    rw [star_mul, hQ.1.isSelfAdjoint.star_eq] at this
    rw [mul_sub, mul_one, this, sub_self]
  have hsub_orth_U : normalizedTrace (star U * (X - Z)) = 0 := by
    have hsplit : X - Z = (X - matrixSubmoduleTraceProjection (matrixUnitSpan W) X) -
        (1 - Q) * X * (1 - Q) := by simp only [Z]; abel
    rw [hsplit, mul_sub, normalizedTrace_sub,
      matrixSubmoduleTraceProjection_orth (matrixUnitSpan W) X hU, zero_sub]
    have hz : star U * ((1 - Q) * X * (1 - Q)) = 0 := by
      rw [← mul_assoc, ← mul_assoc, hU_orth_Q, zero_mul, zero_mul]
    rw [hz, normalizedTrace_zero, neg_zero]
  have hsub_orth_V : normalizedTrace (star ((1 - Q) * V * (1 - Q)) * (X - Z)) = 0 := by
    have hQ1 : IsStarProjection (1 - Q) := hQ.1.one_sub
    have hZ1 : (1 - Q) * matrixSubmoduleTraceProjection (matrixUnitSpan W) X = 0 := by
      have hm := hQ.2 _ (matrixSubmoduleTraceProjection_mem (matrixUnitSpan W) X)
      rw [sub_mul, one_mul, hm.1, sub_self]
    have h1Q : (1 - Q) * (X - Z) * (1 - Q) = 0 := by
      have h1 : (1 - Q) * ((1 - Q) * X * (1 - Q)) * (1 - Q) = (1 - Q) * X * (1 - Q) := by
        calc (1 - Q) * ((1 - Q) * X * (1 - Q)) * (1 - Q)
            = ((1 - Q) * (1 - Q)) * X * ((1 - Q) * (1 - Q)) := by simp only [mul_assoc]
          _ = (1 - Q) * X * (1 - Q) := by rw [hQ1.isIdempotentElem.eq]
      calc (1 - Q) * (X - Z) * (1 - Q)
          = (1 - Q) * X * (1 - Q) - (1 - Q) * Z * (1 - Q) := by noncomm_ring
        _ = (1 - Q) * X * (1 - Q) - (1 - Q) * ((1 - Q) * X * (1 - Q)) * (1 - Q) := by
              simp only [Z, mul_add, hZ1, zero_add]
        _ = 0 := by rw [h1, sub_self]
    calc normalizedTrace (star ((1 - Q) * V * (1 - Q)) * (X - Z))
        = normalizedTrace ((1 - Q) * (star V * (1 - Q) * (X - Z))) := by
            simp only [star_mul, hQ1.isSelfAdjoint.star_eq, mul_assoc]
      _ = normalizedTrace (star V * ((1 - Q) * (X - Z) * (1 - Q))) := by
            rw [normalizedTrace_mul_comm (1 - Q)]; simp only [mul_assoc]
      _ = 0 := by rw [h1Q, mul_zero, normalizedTrace_zero]
  rw [star_add, add_mul, normalizedTrace_add, hsub_orth_U, hsub_orth_V, add_zero]

end UnitSpanAndCompletion

/-! ## 4. Completed Expectation Error Bound -/

section CompletedExpectationError

variable {d : ℕ} [NeZero d] {μ : Type*} [Fintype μ] [DecidableEq μ]

omit [NeZero d] in
private theorem matrixRectangles_sum_hsNorm_sq'
    (P : μ → CMatrix d) (X : μ → μ → CMatrix d)
    (hP : ∀ i, IsStarProjection (P i))
    (horth : Pairwise (fun i j => P i * P j = 0))
    (hl : ∀ i j, P i * X i j = X i j) (hr : ∀ i j, X i j * P j = X i j) :
    hsNorm (∑ i, ∑ j, X i j) ^ 2 = ∑ i, ∑ j, hsNorm (X i j) ^ 2 := by
  have hrows : ∀ i, P i * (∑ j, X i j) = ∑ j, X i j := fun i => by
    simp only [Finset.mul_sum, hl]
  rw [matrixOrthogonalRectangles_sum_hsNorm_sq P (fun i => ∑ j, X i j) hP horth hrows]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hl' : ∀ j, P j * star (X i j) = star (X i j) := fun j => by
    simpa only [star_mul, (hP j).isSelfAdjoint.star_eq] using congrArg star (hr i j)
  have h1 := matrixOrthogonalRectangles_sum_hsNorm_sq P (fun j => star (X i j)) hP horth hl'
  rw [← star_sum] at h1
  simpa only [Matrix.star_eq_conjTranspose, hsNorm_conjTranspose] using h1

omit [DecidableEq μ] in
private theorem matrixSubmoduleTraceProjection_unitSpan_decompose
    (E : μ → CMatrix d) (W : μ → μ → CMatrix d)
    (hE : ∀ i, IsStarProjection (E i)) (horth : Pairwise (fun i j => E i * E j = 0))
    (hsupport : ∀ i j, E i * W i j = W i j ∧ W i j * E j = W i j) (X : CMatrix d) :
    matrixSubmoduleTraceProjection (matrixUnitSpan W) X =
      ∑ i, ∑ j, (finiteMatrixHilbertEquiv d).symm
        ((matrixRectangleLineProjection (E i) (E j) (W i j) (hsupport i j).1 (hsupport i j).2
          (matrixRectangleVector (E i) (E j) (E i * X * E j)
            (by rw [← mul_assoc, ← mul_assoc, (hE i).isIdempotentElem.eq])
            (by rw [mul_assoc, (hE j).isIdempotentElem.eq]))).val) := by
  letI : CompleteSpace (FiniteMatrixHilbert d) := FiniteDimensional.complete ℂ _
  let comp : μ → μ → CMatrix d := fun i j =>
    (finiteMatrixHilbertEquiv d).symm
      ((matrixRectangleLineProjection (E i) (E j) (W i j) (hsupport i j).1 (hsupport i j).2
        (matrixRectangleVector (E i) (E j) (E i * X * E j)
          (by rw [← mul_assoc, ← mul_assoc, (hE i).isIdempotentElem.eq])
          (by rw [mul_assoc, (hE j).isIdempotentElem.eq]))).val)
  have hcomp_mem : ∀ i j, comp i j ∈ matrixUnitSpan W := fun i j => by
    letI : CompleteSpace (matrixRectangleHilbert (E i) (E j)) := FiniteDimensional.complete ℂ _
    have hm := Submodule.starProjection_apply_mem
      (ℂ ∙ matrixRectangleVector (E i) (E j) (W i j) (hsupport i j).1 (hsupport i j).2)
      (matrixRectangleVector (E i) (E j) (E i * X * E j)
        (by rw [← mul_assoc, ← mul_assoc, (hE i).isIdempotentElem.eq])
        (by rw [mul_assoc, (hE j).isIdempotentElem.eq]))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
    have hEq : comp i j = c • W i j := by
      have hval := congrArg Subtype.val hc
      have h1 : finiteMatrixHilbertEquiv d (c • W i j) = finiteMatrixHilbertEquiv d (comp i j) := by
        simpa [comp, matrixRectangleLineProjection, matrixRectangleVector] using hval
      exact ((finiteMatrixHilbertEquiv d).injective h1).symm
    rw [hEq]
    exact Submodule.smul_mem _ c (matrixUnitSpan_mem_basis W i j)
  have hcomp_rect : ∀ i j, E i * comp i j = comp i j ∧ comp i j * E j = comp i j := fun i j =>
    (matrixRectangleLineProjection (E i) (E j) (W i j) (hsupport i j).1 (hsupport i j).2
      (matrixRectangleVector (E i) (E j) (E i * X * E j)
        (by rw [← mul_assoc, ← mul_assoc, (hE i).isIdempotentElem.eq])
        (by rw [mul_assoc, (hE j).isIdempotentElem.eq]))).prop
  set Z : CMatrix d := ∑ i, ∑ j, comp i j
  have hZ_mem : Z ∈ matrixUnitSpan W :=
    Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => hcomp_mem i j
  have hZ_orth : ∀ Y ∈ matrixUnitSpan W, normalizedTrace (star Y * (X - Z)) = 0 := by
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨⟨i, j⟩, rfl⟩
      dsimp only [Function.uncurry]
      -- Trace pairing with W i j picks out only the (i, j) corner!
      have hWX : normalizedTrace (star (W i j) * X) = normalizedTrace (star (W i j) * (E i * X * E j)) := by
        have h1 : star (W i j) = E j * star (W i j) * E i := by
          have hl := congrArg star (hsupport i j).1
          have hr := congrArg star (hsupport i j).2
          rw [star_mul, (hE i).isSelfAdjoint.star_eq] at hl
          rw [star_mul, (hE j).isSelfAdjoint.star_eq] at hr
          calc star (W i j) = star (W i j) * E i := hl.symm
            _ = (E j * star (W i j)) * E i := by rw [hr]
        calc normalizedTrace (star (W i j) * X)
            = normalizedTrace ((E j * star (W i j) * E i) * X) := by conv_lhs => rw [h1]
          _ = normalizedTrace (star (W i j) * (E i * X * E j)) := by
                rw [mul_assoc (E j), mul_assoc (E j), normalizedTrace_mul_comm (E j)]
                simp only [mul_assoc]
      have hWZ : normalizedTrace (star (W i j) * Z) = normalizedTrace (star (W i j) * comp i j) := by
        simp only [Z, Finset.mul_sum, normalizedTrace_sum]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · intro l _ hlj
            have hhr : E j * star (W i j) = star (W i j) := by
              simpa [star_mul, (hE j).isSelfAdjoint.star_eq] using congrArg star (hsupport i j).2
            calc normalizedTrace (star (W i j) * comp i l)
                = normalizedTrace ((E j * star (W i j)) * comp i l) := by rw [hhr]
              _ = normalizedTrace (star (W i j) * (comp i l * E j)) := by
                    rw [mul_assoc, normalizedTrace_mul_comm (E j), mul_assoc]
              _ = normalizedTrace (star (W i j) * (comp i l * (E l * E j))) := by
                    rw [← mul_assoc (comp i l), (hcomp_rect i l).2]
              _ = 0 := by rw [horth hlj, mul_zero, mul_zero, normalizedTrace_zero]
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro k _ hki
          refine Finset.sum_eq_zero fun l _ => ?_
          have hhl : star (W i j) * E i = star (W i j) := by
            simpa [star_mul, (hE i).isSelfAdjoint.star_eq] using congrArg star (hsupport i j).1
          calc normalizedTrace (star (W i j) * comp k l)
              = normalizedTrace ((star (W i j) * E i) * (E k * comp k l)) := by
                  rw [hhl, (hcomp_rect k l).1]
            _ = normalizedTrace (star (W i j) * ((E i * E k) * comp k l)) := by simp only [mul_assoc]
            _ = 0 := by rw [horth hki.symm, zero_mul, mul_zero, normalizedTrace_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [mul_sub, normalizedTrace_sub, hWX, hWZ, ← normalizedTrace_sub, ← mul_sub]
      letI : CompleteSpace (matrixRectangleHilbert (E i) (E j)) := FiniteDimensional.complete ℂ _
      set vij := matrixRectangleVector (E i) (E j) (E i * X * E j)
        (by rw [← mul_assoc, ← mul_assoc, (hE i).isIdempotentElem.eq])
        (by rw [mul_assoc, (hE j).isIdempotentElem.eq])
      have horth_ij :=
        (ℂ ∙ matrixRectangleVector (E i) (E j) (W i j) (hsupport i j).1 (hsupport i j).2).sub_starProjection_mem_orthogonal
        vij
      rw [Submodule.mem_orthogonal] at horth_ij
      have h0 := horth_ij (matrixRectangleVector (E i) (E j) (W i j) (hsupport i j).1 (hsupport i j).2)
        (Submodule.mem_span_singleton_self _)
      have hdiff : ((vij -
          (ℂ ∙ matrixRectangleVector (E i) (E j) (W i j) (hsupport i j).1 (hsupport i j).2).starProjection
            vij) : matrixRectangleHilbert (E i) (E j)).val =
          finiteMatrixHilbertEquiv d (E i * X * E j - comp i j) := by
        simp [comp, vij, map_sub, matrixRectangleVector, matrixRectangleLineProjection]
      change inner ℂ (finiteMatrixHilbertEquiv d (W i j)) _ = 0 at h0
      rw [hdiff, finiteMatrixHilbert_inner] at h0
      exact h0
    | zero => rw [star_zero, zero_mul, normalizedTrace_zero]
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [star_add, add_mul, normalizedTrace_add, ih₁, ih₂, add_zero]
    | smul c y _ ih => rw [star_smul, smul_mul_assoc, normalizedTrace_smul, ih, mul_zero]
  -- Conclude matrixSubmoduleTraceProjection (matrixUnitSpan W) X = Z by uniqueness of orthogonal projection
  have hdiff_mem : matrixSubmoduleTraceProjection (matrixUnitSpan W) X - Z ∈ matrixUnitSpan W :=
    Submodule.sub_mem _ (matrixSubmoduleTraceProjection_mem _ X) hZ_mem
  have hdiff_orth : normalizedTrace (star (matrixSubmoduleTraceProjection (matrixUnitSpan W) X - Z) *
      (matrixSubmoduleTraceProjection (matrixUnitSpan W) X - Z)) = 0 := by
    have hsplit : matrixSubmoduleTraceProjection (matrixUnitSpan W) X - Z =
        (X - Z) - (X - matrixSubmoduleTraceProjection (matrixUnitSpan W) X) := by abel
    conv_lhs => arg 1; arg 2; rw [hsplit]
    rw [mul_sub, normalizedTrace_sub, hZ_orth _ hdiff_mem,
      matrixSubmoduleTraceProjection_orth _ X hdiff_mem, sub_zero]
  have hhs : hsNorm (matrixSubmoduleTraceProjection (matrixUnitSpan W) X - Z) ^ 2 = 0 := by
    have := congrArg Complex.re hdiff_orth
    rw [normalizedTrace_gram, Complex.ofReal_re, Complex.zero_re] at this
    exact this
  exact sub_eq_zero.mp ((hsNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp hhs))

theorem matrixUnitSpan_completed_expectation_bound
    (F : CMatrix d →ₗ[ℂ] CMatrix d) (hF : ∀ X, hsNorm (F X) ≤ hsNorm X)
    (E : μ → CMatrix d) (W : μ → μ → CMatrix d)
    (hE : ∀ i, IsStarProjection (E i)) (horth : Pairwise (fun i j => E i * E j = 0))
    (hsupport : ∀ i j, E i * W i j = W i j ∧ W i j * E j = W i j)
    (hinv : ∀ i j X, X ∈ matrixRectangleSubmodule (E i) (E j) →
      F X ∈ matrixRectangleSubmodule (E i) (E j))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ i j, ‖matrixRectangleHilbertMap F (E i) (E j) (hinv i j) -
      matrixRectangleLineProjection (E i) (E j) (W i j) (hsupport i j).1 (hsupport i j).2‖ ≤ C)
    (Q : CMatrix d) (hQ : IsStarProjection Q) (A : StarSubalgebra ℂ (CMatrix d))
    (hexpect : ∀ X, matrixTraceProjection A X = matrixSubmoduleTraceProjection (matrixUnitSpan W) X +
      (1 - Q) * X * (1 - Q)) :
    matrixMixedNorm (F - matrixTraceProjection A) ≤ C +
      Real.sqrt (2 * (normalizedTrace (1 - ∑ i, E i)).re) + Real.sqrt (normalizedTrace (1 - Q)).re := by
  set P := ∑ i, E i
  have hP : IsStarProjection P := matrixProjection_sum E hE horth
  have hnonneg : 0 ≤ C + Real.sqrt (2 * (normalizedTrace (1 - P)).re) +
      Real.sqrt (normalizedTrace (1 - Q)).re := by positivity
  refine matrixMixedNorm_le_of_unit_bound _ _ hnonneg fun X hX => ?_
  rw [LinearMap.sub_apply, hexpect X]
  -- Decompose X = P * X * P + (X - P * X * P)
  have hPXP : P * X * P = ∑ i, ∑ j, E i * X * E j := by
    simp only [P, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
  have hFX_split : F X - (matrixSubmoduleTraceProjection (matrixUnitSpan W) X + (1 - Q) * X * (1 - Q)) =
      (F (P * X * P) - matrixSubmoduleTraceProjection (matrixUnitSpan W) X) +
      F (X - P * X * P) - (1 - Q) * X * (1 - Q) := by
    rw [map_sub]; abel
  rw [hFX_split]
  -- Term 1: hsNorm (F (P * X * P) - matrixSubmoduleTraceProjection (matrixUnitSpan W) X) ≤ C
  have hterm1 : hsNorm (F (P * X * P) - matrixSubmoduleTraceProjection (matrixUnitSpan W) X) ≤ C := by
    let D : μ → μ → CMatrix d := fun i j =>
      F (E i * X * E j) - (finiteMatrixHilbertEquiv d).symm
        ((matrixRectangleLineProjection (E i) (E j) (W i j) (hsupport i j).1 (hsupport i j).2
          (matrixRectangleVector (E i) (E j) (E i * X * E j)
            (by rw [← mul_assoc, ← mul_assoc, (hE i).isIdempotentElem.eq])
            (by rw [mul_assoc, (hE j).isIdempotentElem.eq]))).val)
    have hsumD : F (P * X * P) - matrixSubmoduleTraceProjection (matrixUnitSpan W) X = ∑ i, ∑ j, D i j := by
      rw [hPXP, map_sum, matrixSubmoduleTraceProjection_unitSpan_decompose E W hE horth hsupport X]
      simp_rw [map_sum, ← Finset.sum_sub_distrib]
      rfl
    have hDl : ∀ i j, E i * D i j = D i j := fun i j => by
      have h1 := (hinv i j (E i * X * E j) ⟨by rw [← mul_assoc, ← mul_assoc, (hE i).isIdempotentElem.eq],
        by rw [mul_assoc, (hE j).isIdempotentElem.eq]⟩).1
      set w := matrixRectangleLineProjection (E i) (E j) (W i j) (hsupport i j).1 (hsupport i j).2
        (matrixRectangleVector (E i) (E j) (E i * X * E j)
          (by rw [← mul_assoc, ← mul_assoc, (hE i).isIdempotentElem.eq])
          (by rw [mul_assoc, (hE j).isIdempotentElem.eq]))
      have hw1 : E i * (finiteMatrixHilbertEquiv d).symm w.val = (finiteMatrixHilbertEquiv d).symm w.val := w.prop.1
      change E i * (F (E i * X * E j) - (finiteMatrixHilbertEquiv d).symm w.val) =
        F (E i * X * E j) - (finiteMatrixHilbertEquiv d).symm w.val
      rw [mul_sub, h1, hw1]
    have hDr : ∀ i j, D i j * E j = D i j := fun i j => by
      have h1 := (hinv i j (E i * X * E j) ⟨by rw [← mul_assoc, ← mul_assoc, (hE i).isIdempotentElem.eq],
        by rw [mul_assoc, (hE j).isIdempotentElem.eq]⟩).2
      set w := matrixRectangleLineProjection (E i) (E j) (W i j) (hsupport i j).1 (hsupport i j).2
        (matrixRectangleVector (E i) (E j) (E i * X * E j)
          (by rw [← mul_assoc, ← mul_assoc, (hE i).isIdempotentElem.eq])
          (by rw [mul_assoc, (hE j).isIdempotentElem.eq]))
      have hw2 : (finiteMatrixHilbertEquiv d).symm w.val * E j = (finiteMatrixHilbertEquiv d).symm w.val := w.prop.2
      change (F (E i * X * E j) - (finiteMatrixHilbertEquiv d).symm w.val) * E j =
        F (E i * X * E j) - (finiteMatrixHilbertEquiv d).symm w.val
      rw [sub_mul, h1, hw2]
    have hDij_bound : ∀ i j, hsNorm (D i j) ^ 2 ≤ C ^ 2 * hsNorm (E i * X * E j) ^ 2 := fun i j => by
      let v := matrixRectangleVector (E i) (E j) (E i * X * E j)
        (by rw [← mul_assoc, ← mul_assoc, (hE i).isIdempotentElem.eq])
        (by rw [mul_assoc, (hE j).isIdempotentElem.eq])
      have hle := ((matrixRectangleHilbertMap F (E i) (E j) (hinv i j) -
        matrixRectangleLineProjection (E i) (E j) (W i j) (hsupport i j).1 (hsupport i j).2).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hbound i j) (norm_nonneg v))
      have hL : ‖(matrixRectangleHilbertMap F (E i) (E j) (hinv i j) -
          matrixRectangleLineProjection (E i) (E j) (W i j) (hsupport i j).1 (hsupport i j).2) v‖ =
          hsNorm (D i j) := by
        rw [← finiteMatrixHilbert_norm d (D i j)]
        change ‖finiteMatrixHilbertEquiv d (F (E i * X * E j)) - _‖ = ‖finiteMatrixHilbertEquiv d (D i j)‖
        congr 1
      have hR : ‖v‖ = hsNorm (E i * X * E j) := finiteMatrixHilbert_norm d _
      rw [hL, hR] at hle
      have hsq := (sq_le_sq₀ (hsNorm_nonneg _) (mul_nonneg hC (hsNorm_nonneg _))).mpr hle
      rwa [mul_pow] at hsq
    have hsq : hsNorm (F (P * X * P) - matrixSubmoduleTraceProjection (matrixUnitSpan W) X) ^ 2 ≤ C ^ 2 := by
      rw [hsumD, matrixRectangles_sum_hsNorm_sq' E D hE horth hDl hDr]
      have hsum_le : ∑ i, ∑ j, hsNorm (D i j) ^ 2 ≤ C ^ 2 * ∑ i, ∑ j, hsNorm (E i * X * E j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => hDij_bound i j
      have hPXP_sq : ∑ i, ∑ j, hsNorm (E i * X * E j) ^ 2 = hsNorm (P * X * P) ^ 2 := by
        rw [hPXP, matrixRectangles_sum_hsNorm_sq' E (fun i j => E i * X * E j) hE horth
          (fun i j => by rw [← mul_assoc, ← mul_assoc, (hE i).isIdempotentElem.eq])
          (fun i j => by rw [mul_assoc, (hE j).isIdempotentElem.eq])]
      have hPXP_le1 : hsNorm (P * X * P) ^ 2 ≤ 1 := by
        have h1 : hsNorm (P * X * P) ≤ 1 :=
          (hsNorm_mul_le_right (P * X) P).trans <|
          (mul_le_mul_of_nonneg_right (hsNorm_mul_le_left P X) (matrixOpNorm_nonneg P)).trans <| by
            have hPn : matrixOpNorm P ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hP.nonneg).mpr hP.le_one
            have hXn : hsNorm X ≤ 1 := (hsNorm_le_matrixOpNorm X).trans hX
            exact mul_le_one₀ (mul_le_one₀ hPn (hsNorm_nonneg X) hXn) (matrixOpNorm_nonneg P) hPn
        nlinarith [hsNorm_nonneg (P * X * P)]
      exact hsum_le.trans (by rw [hPXP_sq]; nlinarith [sq_nonneg C])
    exact (sq_le_sq₀ (hsNorm_nonneg _) hC).mp hsq
  -- Term 2: hsNorm (F (X - P * X * P)) ≤ √(2 * tr (1 - P))
  have hterm2 : hsNorm (F (X - P * X * P)) ≤ Real.sqrt (2 * (normalizedTrace (1 - P)).re) := by
    refine (hF _).trans ?_
    have hsplit : X - P * X * P = (1 - P) * X + P * X * (1 - P) := by noncomm_ring
    have horth_res : hsNorm ((1 - P) * X + P * X * (1 - P)) ^ 2 =
        hsNorm ((1 - P) * X) ^ 2 + hsNorm (P * X * (1 - P)) ^ 2 := by
      have hcross : normalizedTrace (star ((1 - P) * X) * (P * X * (1 - P))) = 0 := by
        have h1 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP.isIdempotentElem.eq, sub_self]
        calc normalizedTrace (star ((1 - P) * X) * (P * X * (1 - P)))
            = normalizedTrace (star X * ((1 - P) * P) * X * (1 - P)) := by
                simp only [star_mul, hP.one_sub.isSelfAdjoint.star_eq, mul_assoc]
          _ = 0 := by rw [h1, mul_zero, zero_mul, zero_mul, normalizedTrace_zero]
      have h1 := congrArg Complex.re (normalizedTrace_gram ((1 - P) * X + P * X * (1 - P)))
      simp only [star_add, add_mul, mul_add, normalizedTrace_add, hcross, zero_add,
        normalizedTrace_gram, Complex.ofReal_re, Complex.add_re] at h1
      have hcross2 : normalizedTrace (star (P * X * (1 - P)) * ((1 - P) * X)) = 0 := by
        have := congrArg star hcross
        rw [← normalizedTrace_star, star_mul, star_star, star_zero] at this
        exact this
      simp only [hcross2, Complex.zero_re, add_zero] at h1
      exact h1.symm
    have h1 : hsNorm ((1 - P) * X) ^ 2 ≤ (normalizedTrace (1 - P)).re := by
      have hle : hsNorm ((1 - P) * X) ≤ hsNorm (1 - P) := by
        have := hsNorm_mul_le_right (1 - P) X
        nlinarith [hsNorm_nonneg (1 - P)]
      have hsq := (sq_le_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mpr hle
      rwa [hsNorm_projection_sq hP.one_sub] at hsq
    have h2 : hsNorm (P * X * (1 - P)) ^ 2 ≤ (normalizedTrace (1 - P)).re := by
      have hPn : matrixOpNorm P ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hP.nonneg).mpr hP.le_one
      have hPX : matrixOpNorm (P * X) ≤ 1 :=
        (norm_mul_le P X).trans (mul_le_one₀ hPn (matrixOpNorm_nonneg X) hX)
      have hle : hsNorm (P * X * (1 - P)) ≤ hsNorm (1 - P) := by
        have := hsNorm_mul_le_left (P * X) (1 - P)
        nlinarith [hsNorm_nonneg (1 - P)]
      have hsq := (sq_le_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mpr hle
      rwa [hsNorm_projection_sq hP.one_sub] at hsq
    rw [hsplit]
    apply Real.le_sqrt_of_sq_le
    linarith
  -- Term 3: hsNorm ((1 - Q) * X * (1 - Q)) ≤ √(tr (1 - Q))
  have hterm3 : hsNorm ((1 - Q) * X * (1 - Q)) ≤ Real.sqrt (normalizedTrace (1 - Q)).re := by
    have hQn : matrixOpNorm (1 - Q) ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hQ.one_sub.nonneg).mpr hQ.one_sub.le_one
    have hle : hsNorm ((1 - Q) * X * (1 - Q)) ≤ hsNorm (1 - Q) :=
      (hsNorm_mul_le_right ((1 - Q) * X) (1 - Q)).trans <|
      (mul_le_mul_of_nonneg_right (hsNorm_mul_le_right (1 - Q) X) (matrixOpNorm_nonneg (1 - Q))).trans <| by
        calc hsNorm (1 - Q) * matrixOpNorm X * matrixOpNorm (1 - Q)
            ≤ hsNorm (1 - Q) * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hX (hsNorm_nonneg _)) hQn
                (matrixOpNorm_nonneg _) (mul_nonneg (hsNorm_nonneg _) zero_le_one)
          _ = hsNorm (1 - Q) := by ring
    apply Real.le_sqrt_of_sq_le
    have hsq := (sq_le_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mpr hle
    rwa [hsNorm_projection_sq hQ.one_sub] at hsq
  have htri1 : hsNorm (((F (P * X * P) - matrixSubmoduleTraceProjection (matrixUnitSpan W) X) +
      F (X - P * X * P)) - (1 - Q) * X * (1 - Q)) ≤
      hsNorm ((F (P * X * P) - matrixSubmoduleTraceProjection (matrixUnitSpan W) X) +
        F (X - P * X * P)) + hsNorm ((1 - Q) * X * (1 - Q)) := by
    rw [sub_eq_add_neg]
    exact (hsNorm_add_le _ _).trans (by rw [hsNorm_neg])
  have htri2 := hsNorm_add_le (F (P * X * P) - matrixSubmoduleTraceProjection (matrixUnitSpan W) X)
      (F (X - P * X * P))
  linarith

end CompletedExpectationError

end MIPStar.Connes.MatrixKit

namespace MIPStar.Connes.AltPort

export MatrixKit (
  symmetric_eigenbasis_norm_le symmetric_eigenbasis_sub_lineProjection_norm_le
  operator_lineProjection_of_fixed_error
  matrixRectangleSubmodule matrixBimodule_rectangle_invariant matrixRectangleHilbert
  matrixRectangleVector matrixRectangleVector_ne_zero
  matrixRectangleHilbertMap matrixRectangleHilbertMap_isSymmetric
  exists_matrixRectangle_orthonormal_eigenbasis exists_matrixRectangle_rescaled_eigenvector
  matrixRectangle_fixed_error_lower matrixRectangleLineProjection
  matrixRectangleLineProjection_distance_sq
  matrixSubmoduleTraceProjection matrixUnitSpan
  matrixUnitCompletionAlgebra matrixUnitCompletionAlgebra_expectation
  matrixUnitSpan_completed_expectation_bound
)

end MIPStar.Connes.AltPort
