/- MatrixKit: derived from Gao-Yu-Zhi, explicit-linear-system-game-formalization,
   https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization
   commit 714041680d5a7125d0f475d63241e433fce65713.  Rewritten against Mathlib by
   an AI agent with their files in view; many lines coincide with theirs.  Not
   independent work.  See third_party/gao-yu-zhi/README.md. -/
module

public import GaoYuZhi.MatrixKit

/-!
# MatrixKit.Extras — Additional Mathlib-native matrix & C*-algebra helpers

Mathlib-native proofs of standard C*-algebra, spectral cut,
partial-isometry, Hermitian splitting, projection overlap, and pairing lemmas
that complement `MatrixKit` without invalidating Layer-A caches.
-/

@[expose] public section

namespace MIPStar.Connes.MatrixKit

open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra
open scoped AltPort.CPCompat

/-! ## 1. Exact C*-algebra contractive right-clamp -/

section CStarClamp

noncomputable def realRightNormFactor (K t : ℝ) : ℝ := K / Real.sqrt (max (K ^ 2) t)

theorem realRightNormFactor_continuous (K : ℝ) (hK : 0 < K) :
    Continuous (realRightNormFactor K) := by
  refine continuous_const.div (Real.continuous_sqrt.comp (continuous_const.max continuous_id)) ?_
  intro t
  exact (Real.sqrt_pos.2 ((sq_pos_of_pos hK).trans_le (le_max_left _ _))).ne'

theorem realRightNormFactor_eq_one (K t : ℝ) (hK : 0 < K) (ht : t ≤ K ^ 2) :
    realRightNormFactor K t = 1 := by
  rw [realRightNormFactor, max_eq_left ht, Real.sqrt_sq hK.le, div_self hK.ne']

theorem realRightNormFactor_square_bound (K t : ℝ) (hK : 0 < K) (ht : 0 ≤ t) :
    ‖realRightNormFactor K t * t * realRightNormFactor K t‖ ≤ K ^ 2 := by
  have hm : 0 < max (K ^ 2) t := (sq_pos_of_pos hK).trans_le (le_max_left _ _)
  have he : realRightNormFactor K t * t * realRightNormFactor K t = K ^ 2 * t / max (K ^ 2) t := by
    calc realRightNormFactor K t * t * realRightNormFactor K t
        = K ^ 2 * t / Real.sqrt (max (K ^ 2) t) ^ 2 := by unfold realRightNormFactor; ring
      _ = K ^ 2 * t / max (K ^ 2) t := by rw [Real.sq_sqrt hm.le]
  rw [he, Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg K) ht) hm.le)]
  exact (div_le_iff₀ hm).mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg K))

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

noncomputable def cstarRightNormClamp (K : ℝ) (a : A) : A :=
  a * cfc (realRightNormFactor K) (star a * a)

theorem cstarRightNormClamp_gram (K : ℝ) (hK : 0 < K) (a : A) :
    star (cstarRightNormClamp K a) * cstarRightNormClamp K a =
      cfc (fun t => realRightNormFactor K t * t * realRightNormFactor K t) (star a * a) := by
  have hc : ContinuousOn (realRightNormFactor K) (spectrum ℝ (star a * a)) :=
    (realRightNormFactor_continuous K hK).continuousOn
  have hs : IsSelfAdjoint (cfc (realRightNormFactor K) (star a * a)) := IsSelfAdjoint.cfc
  rw [cfc_mul (a := star a * a) (fun t : ℝ => realRightNormFactor K t * t) (realRightNormFactor K)
      (hc.mul continuous_id.continuousOn) hc,
    cfc_mul (a := star a * a) (realRightNormFactor K) (fun t : ℝ => t) hc continuous_id.continuousOn,
    cfc_id' ℝ (star a * a) (IsSelfAdjoint.star_mul_self a)]
  simp only [cstarRightNormClamp, star_mul, hs.star_eq, mul_assoc]

theorem cstarRightNormClamp_norm_le (K : ℝ) (hK : 0 < K) (a : A) :
    ‖cstarRightNormClamp K a‖ ≤ K := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  apply (sq_le_sq₀ (norm_nonneg _) hK.le).mp
  rw [sq, ← CStarRing.norm_star_mul_self, cstarRightNormClamp_gram K hK]
  exact norm_cfc_le (sq_nonneg K) (fun t ht =>
    realRightNormFactor_square_bound K t hK (spectrum_nonneg_of_nonneg (star_mul_self_nonneg a) ht))

theorem cstarRightNormClamp_eq_self (K : ℝ) (hK : 0 < K) (a : A) (ha : ‖a‖ ≤ K) :
    cstarRightNormClamp K a = a := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have h1 : cfc (realRightNormFactor K) (star a * a) = (1 : A) := by
    calc cfc (realRightNormFactor K) (star a * a)
        = cfc (fun _ : ℝ => (1 : ℝ)) (star a * a) := by
            refine cfc_congr (fun t ht => realRightNormFactor_eq_one K t hK ?_)
            have hle := IsometricContinuousFunctionalCalculus.norm_spectrum_le (star a * a) ht
              (IsSelfAdjoint.star_mul_self a)
            rw [Real.norm_of_nonneg (spectrum_nonneg_of_nonneg (star_mul_self_nonneg a) ht),
              CStarRing.norm_star_mul_self] at hle
            exact hle.trans (by simpa only [sq] using (sq_le_sq₀ (norm_nonneg a) hK.le).mpr ha)
      _ = 1 := cfc_const_one ℝ (star a * a) (IsSelfAdjoint.star_mul_self a)
  rw [cstarRightNormClamp, h1, mul_one]

theorem map_cstarRightNormClamp (φ : A →⋆ₐ[ℂ] B) (K : ℝ) (hK : 0 < K) (a : A) :
    φ (cstarRightNormClamp K a) = cstarRightNormClamp K (φ a) := by
  simp only [cstarRightNormClamp, map_mul]
  rw [φ.map_cfc (realRightNormFactor K) (star a * a)
    (realRightNormFactor_continuous K hK).continuousOn (map_continuous φ)
    (IsSelfAdjoint.star_mul_self a) ((IsSelfAdjoint.star_mul_self a).map φ), map_mul, map_star]

theorem exists_cstar_exact_norm_lift (φ : A →⋆ₐ[ℂ] B) (a : A) (K : ℝ) (hK : 0 ≤ K)
    (hbound : ‖φ a‖ ≤ K) : ∃ b : A, ‖b‖ ≤ K ∧ φ b = φ a := by
  rcases hK.eq_or_lt with rfl | hK
  · exact ⟨0, by simp, by rw [map_zero]; exact (norm_eq_zero.mp (le_antisymm hbound (norm_nonneg _))).symm⟩
  · exact ⟨cstarRightNormClamp K a, cstarRightNormClamp_norm_le K hK a,
      by rw [map_cstarRightNormClamp φ K hK a, cstarRightNormClamp_eq_self K hK (φ a) hbound]⟩

end CStarClamp

/-! ## 2. Closed low spectral cut -/

section ClosedLowCut

variable {d : ℕ}

theorem matrix_spectral_complement_trace_le_closedLow {A : CMatrix d} (hA : 0 ≤ A) (s : ℝ) :
    (normalizedTrace (1 - matrixSpectralCut A s)).re ≤
      (normalizedTrace (matrixClosedLowSpectralCut A s)).re :=
  normalizedTrace_re_mono (matrix_spectral_complement_le_closedLow hA s)

end ClosedLowCut

/-! ## 3. Commutator products & partial-isometry bounds -/

section CommutatorProducts

variable {d h : ℕ}

theorem hsNorm_commutator_mul_le (U A B : CMatrix d) :
    hsNorm (U * (A * B) - (A * B) * U) ≤
      hsNorm (U * A - A * U) * matrixOpNorm B + matrixOpNorm A * hsNorm (U * B - B * U) := by
  have he : U * (A * B) - (A * B) * U = (U * A - A * U) * B + A * (U * B - B * U) := by noncomm_ring
  rw [he]
  exact (hsNorm_add_le _ _).trans (add_le_add (hsNorm_mul_le_right _ _) (hsNorm_mul_le_left _ _))

theorem hsNorm_unitary_commutator_star (U : UnitaryMatrix d) (X : CMatrix d) :
    hsNorm (U.val * star X - star X * U.val) = hsNorm (U.val * X - X * U.val) := by
  have he := hsNorm_conjTranspose (star U.val * X - X * star U.val)
  rw [← Matrix.star_eq_conjTranspose, star_sub, star_mul, star_mul, star_star] at he
  rw [hsNorm_sub_comm (star X * U.val)] at he
  exact he.trans (hsNorm_unitary_star_commutator U X)

theorem hsNorm_unitary_commutator_gram_le (U : UnitaryMatrix d) (X : CMatrix d)
    (hX : matrixOpNorm X ≤ 1) :
    hsNorm (U.val * (X * star X) - (X * star X) * U.val) ≤ 2 * hsNorm (U.val * X - X * U.val) := by
  have he := hsNorm_commutator_mul_le U.val X (star X)
  rw [matrixOpNorm_star, hsNorm_unitary_commutator_star] at he
  nlinarith [mul_le_mul_of_nonneg_left hX (hsNorm_nonneg (U.val * X - X * U.val))]

theorem matrixPartialIsometry_norm_le_one {X : CMatrix d}
    (hX : IsStarProjection (Xᴴ * X)) : matrixOpNorm X ≤ 1 := by
  have h1 : ‖star X * X‖ ≤ 1 := by
    rw [Matrix.star_eq_conjTranspose]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ hX.nonneg).mpr hX.le_one
  have hsq : matrixOpNorm X ^ 2 ≤ 1 := by
    change ‖X‖ ^ 2 ≤ 1
    simpa only [sq, ← CStarRing.norm_star_mul_self] using h1
  nlinarith [matrixOpNorm_nonneg X]

theorem matrixCoordinateEnergy_partialIsometry_initial_le (U : Fin h → UnitaryMatrix d)
    {X : CMatrix d} (hX : IsStarProjection (Xᴴ * X)) :
    matrixCoordinateEnergy U (Xᴴ * X) ≤ 4 * matrixCoordinateEnergy U X := by
  have hn : matrixOpNorm (star X) ≤ 1 := by rw [matrixOpNorm_star]; exact matrixPartialIsometry_norm_le_one hX
  have hj : ∀ j : Fin h, hsNorm ((U j).val * (Xᴴ * X) - (Xᴴ * X) * (U j).val) ^ 2 ≤
      4 * hsNorm ((U j).val * X - X * (U j).val) ^ 2 := fun j => by
    have h1 := hsNorm_unitary_commutator_gram_le (U j) (star X) hn
    rw [star_star, hsNorm_unitary_commutator_star] at h1
    rw [Matrix.star_eq_conjTranspose] at h1
    have h2 := (sq_le_sq₀ (hsNorm_nonneg _) (mul_nonneg (by norm_num) (hsNorm_nonneg _))).mpr h1
    linarith [h2]
  have he := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun j _ => hj j)
    (lazyMarkovWeight_nonneg h)
  simpa only [matrixCoordinateEnergy, ← Finset.mul_sum, mul_left_comm (lazyMarkovWeight h)] using he

end CommutatorProducts

/-! ## 4. Hilbert–Schmidt rescaling & Hermitian energy splitting -/

section RescalingAndHermitian

variable {d h : ℕ}

theorem normalizedTrace_pairing_smul (a b : ℂ) (X Y : CMatrix d) :
    normalizedTrace (star (a • X) * (b • Y)) = star a * b * normalizedTrace (star X * Y) := by
  rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, normalizedTrace_smul]

theorem exists_matrixHS_positive_rescaling [NeZero d] (X : CMatrix d) (hX : X ≠ 0)
    (M : ℝ) (hM : 0 < M) : ∃ a : ℝ, 0 < a ∧ hsNorm ((a : ℂ) • X) ^ 2 = M := by
  have hn : 0 < hsNorm X := lt_of_le_of_ne (hsNorm_nonneg X) (Ne.symm fun hz => hX ((hsNorm_eq_zero_iff X).mp hz))
  refine ⟨Real.sqrt M / hsNorm X, div_pos (Real.sqrt_pos.mpr hM) hn, ?_⟩
  rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (Real.sqrt_pos.mpr hM) hn)]
  change (Real.sqrt M / hsNorm X * hsNorm X) ^ 2 = M
  rw [div_mul_cancel₀ _ hn.ne', Real.sq_sqrt hM.le]

theorem normalizedTrace_selfAdjoint_real {A : CMatrix d} (hA : IsSelfAdjoint A) :
    ((normalizedTrace A).re : ℂ) = normalizedTrace A := by
  have ht : star (normalizedTrace A) = normalizedTrace A := by rw [← normalizedTrace_star, hA.star_eq]
  have hi := congrArg Complex.im ht
  simp only [Complex.star_def, Complex.conj_im] at hi
  exact Complex.ext rfl (by simp; linarith only [hi])

theorem matrix_selfAdjoint_center {A : CMatrix d} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (A - normalizedTrace A • 1) := by
  change star (A - normalizedTrace A • (1 : CMatrix d)) = _
  rw [star_sub, star_smul, star_one, hA.star_eq, ← normalizedTrace_star, hA.star_eq]

theorem hsNorm_selfAdjoint_add_I_smul_sq [NeZero d] {A B : CMatrix d}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    hsNorm (A + Complex.I • B) ^ 2 = hsNorm A ^ 2 + hsNorm B ^ 2 := by
  have hs : star (A + Complex.I • B) = A - Complex.I • B := by
    simp only [star_add, star_smul, hA.star_eq, hB.star_eq, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hn : hsNorm (A - Complex.I • B) = hsNorm (A + Complex.I • B) := by
    rw [← hs]; exact hsNorm_conjTranspose _
  have hh := parallelogram_law_with_norm ℂ (finiteMatrixHilbertEquiv d A) (finiteMatrixHilbertEquiv d (Complex.I • B))
  simp only [← map_add, ← map_sub, finiteMatrixHilbert_norm, hn, hsNorm_smul, Complex.norm_I, one_mul] at hh
  linarith only [hh]

theorem matrixCoordinateEnergy_selfAdjoint_add_I_smul [NeZero d] (U : Fin h → UnitaryMatrix d)
    {A B : CMatrix d} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    matrixCoordinateEnergy U (A + Complex.I • B) =
      matrixCoordinateEnergy U A + matrixCoordinateEnergy U B := by
  have hj : ∀ j : Fin h, hsNorm ((U j).val * (A + Complex.I • B) - (A + Complex.I • B) * (U j).val) ^ 2 =
      hsNorm ((U j).val * A - A * (U j).val) ^ 2 + hsNorm ((U j).val * B - B * (U j).val) ^ 2 := fun j => by
    simp only [← matrixUnitaryConjugation_sub_hsNorm]
    have he : matrixUnitaryConjugation (U j) (A + Complex.I • B) - (A + Complex.I • B) =
        (matrixUnitaryConjugation (U j) A - A) + Complex.I • (matrixUnitaryConjugation (U j) B - B) := by
      rw [map_add, map_smul, smul_sub]; abel
    rw [he]
    exact hsNorm_selfAdjoint_add_I_smul_sq
      ((hA.map (Unitary.conjStarAlgAut ℂ (CMatrix d) (U j))).sub hA)
      ((hB.map (Unitary.conjStarAlgAut ℂ (CMatrix d) (U j))).sub hB)
  simp only [matrixCoordinateEnergy]
  simp_rw [hj]
  rw [Finset.sum_add_distrib, mul_add]

theorem hsNorm_center_selfAdjoint_add_I_smul_sq [NeZero d] {A B : CMatrix d}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    hsNorm ((A + Complex.I • B) - normalizedTrace (A + Complex.I • B) • 1) ^ 2 =
      hsNorm (A - normalizedTrace A • 1) ^ 2 + hsNorm (B - normalizedTrace B • 1) ^ 2 := by
  have he : (A + Complex.I • B) - normalizedTrace (A + Complex.I • B) • 1 =
      (A - normalizedTrace A • 1) + Complex.I • (B - normalizedTrace B • 1) := by
    rw [normalizedTrace_add, normalizedTrace_smul, add_smul, smul_sub, SemigroupAction.mul_smul]; abel
  rw [he]
  exact hsNorm_selfAdjoint_add_I_smul_sq (matrix_selfAdjoint_center hA) (matrix_selfAdjoint_center hB)

end RescalingAndHermitian

/-! ## 5. Projection rank bounds, sum-sqrt energy, overlap & orthogonal pairings -/

section ProjectionsAndPolar

theorem matrixTraceReal_projection_eq_zero_iff {ι : Type*} [Fintype ι] {r : ℕ} (hr : 0 < r)
    {P : Matrix ι ι ℂ} (hP : IsStarProjection P) : matrixTraceReal r P = 0 ↔ P = 0 := by
  have he : matrixTraceReal r P = rectHSNorm r P ^ 2 := by
    have hh := matrixTraceReal_gram r P
    rwa [hP.isSelfAdjoint.isHermitian.eq, hP.isIdempotentElem.eq] at hh
  rw [he, sq_eq_zero_iff, rectHSNorm_eq_zero_iff hr]

theorem matrixTraceReal_projection_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : 0 < r)
    {P : Matrix ι ι ℂ} (hP : IsStarProjection P) (hne : P ≠ 0) : 0 < matrixTraceReal r P := by
  by_contra hh
  exact hne ((matrixTraceReal_projection_eq_zero_iff hr hP).mp
    (le_antisymm (not_lt.mp hh) (matrixTraceReal_nonneg r hP.nonneg)))

theorem matrixProjection_rank_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : IsStarProjection P) (hne : P ≠ 0) : 0 < P.rank := by
  have hp := matrixTraceReal_projection_pos (by decide : 0 < 1) hP hne
  rw [matrixTraceReal_projection_rank 1 hP, Nat.cast_one, div_one] at hp
  exact_mod_cast hp

theorem matrixProjection_trace_le_half_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (hr : 0 < r) {P Q : Matrix ι ι ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    matrixTraceReal r P ≤ matrixTraceReal r Q / 2 ↔ 2 * P.rank ≤ Q.rank := by
  have hd : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have he : 2 * matrixTraceReal r P ≤ matrixTraceReal r Q ↔ 2 * P.rank ≤ Q.rank := by
    rw [matrixTraceReal_projection_rank r hP, matrixTraceReal_projection_rank r hQ,
      ← mul_div_assoc, div_le_div_iff_of_pos_right hd]
    norm_cast
  exact ⟨fun hh => he.mp (by linarith), fun hh => by have := he.mpr hh; linarith⟩

theorem matrixProjection_rank_sub_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hle : Q ≤ P) (hne : Q ≠ 0) : (P - Q).rank < P.rank := by
  have hr := matrixProjection_rank_sub_add hP hQ hle
  have hq := matrixProjection_rank_pos hQ hne
  omega

theorem rectHSNorm_rectAbs_commutator_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (r : ℕ)
    (U : Matrix.unitaryGroup κ ℂ) (V : Matrix.unitaryGroup ι ℂ) (X : Matrix ι κ ℂ) :
    rectHSNorm r (U.val * matrixRectAbs X - matrixRectAbs X * U.val) ^ 2 ≤
      2 * rectHSNorm r (V.val * X - X * U.val) ^ 2 := by
  have he := rectHSNorm_rectAbs_sub_sq_le r (V.val * X) (X * U.val)
  rw [matrixRectAbs_unitary_left] at he
  have hid : U.val * (matrixRectAbs X - matrixRectAbs (X * U.val)) =
      U.val * matrixRectAbs X - matrixRectAbs X * U.val := by
    rw [Matrix.mul_sub, ← matrixRectAbs_unitary_right_intertwine]
  rw [← hid, rectHSNorm_unitary_mul]
  exact he

theorem matrixIntertwiningEnergy_rectAbs_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {h : ℕ} (r : ℕ)
    (U : Fin h → Matrix.unitaryGroup κ ℂ) (V : Fin h → Matrix.unitaryGroup ι ℂ)
    (X : Matrix ι κ ℂ) :
    matrixIntertwiningEnergy r U U (matrixRectAbs X) ≤ 2 * matrixIntertwiningEnergy r U V X := by
  have he := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun j _ => rectHSNorm_rectAbs_commutator_sq_le r (U j) (V j) X)
    (lazyMarkovWeight_nonneg h)
  simpa only [matrixIntertwiningEnergy, ← Finset.mul_sum, mul_left_comm (lazyMarkovWeight h) 2] using he

theorem matrixCoordinateEnergy_projection_sum_sqrt_le {μ : Type*} [Fintype μ] [DecidableEq μ]
    {d h : ℕ} (U : Fin h → UnitaryMatrix d) (F : μ → CMatrix d)
    (hF : ∀ i, IsStarProjection (F i)) :
    matrixCoordinateEnergy U (CFC.sqrt (∑ i, F i)) ≤ 2 * ∑ i, matrixCoordinateEnergy U (F i) := by
  have he := matrixIntertwiningEnergy_rectAbs_le d U
    (fun j => matrixProjectionBlockUnitary d hF (U j)) (matrixProjectionColumn hF)
  have hc := matrixProjectionColumn_energy_le d hF U
  rw [matrixRectAbs, matrixProjectionColumn_gram] at he
  simp only [matrixIntertwiningEnergy_eq_coordinate] at he hc
  exact he.trans (mul_le_mul_of_nonneg_left hc (by norm_num))

theorem matrixProjection_overlap_trace {d : ℕ} {P A B : CMatrix d}
    (hP : IsStarProjection P) (hA : IsStarProjection A) (hB : IsStarProjection B)
    (hAP : A ≤ P) (hBP : B ≤ P) :
    (normalizedTrace A).re + (normalizedTrace B).re - (normalizedTrace P).re ≤
      (normalizedTrace (A * B)).re := by
  have hp := (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg (P - A) (P - B)
    (sub_nonneg.mpr hAP) (sub_nonneg.mpr hBP))).1
  rw [sub_mul, mul_sub, mul_sub, hP.isIdempotentElem.eq,
    (projection_le_iff_mul_eq_right hB hP).mp hBP, (projection_le_iff_mul_eq_left hA hP).mp hAP,
    normalizedTrace_sub, normalizedTrace_sub, normalizedTrace_sub,
    Complex.sub_re, Complex.sub_re, Complex.sub_re] at hp
  linarith

theorem hsNorm_star_mul_sq_trace {d : ℕ} (U V : CMatrix d) :
    hsNorm (star U * V) ^ 2 = (normalizedTrace ((U * star U) * (V * star V))).re := by
  have he := congrArg Complex.re (normalizedTrace_gram (star U * V))
  simp only [star_mul, star_star, Complex.ofReal_re] at he
  rw [mul_assoc (star V), normalizedTrace_mul_comm (star V), mul_assoc] at he
  simpa only [mul_assoc] using he.symm

theorem matrixPartialIsometries_overlap_mass {d : ℕ} {P U V : CMatrix d}
    (hP : IsStarProjection P) (hU : IsStarProjection (U * star U))
    (hV : IsStarProjection (V * star V)) (hUP : U * star U ≤ P) (hVP : V * star V ≤ P) :
    hsNorm U ^ 2 + hsNorm V ^ 2 - (normalizedTrace P).re ≤ hsNorm (star U * V) ^ 2 := by
  have he := matrixProjection_overlap_trace hP hU hV hUP hVP
  rw [normalizedTrace_mul_comm U, normalizedTrace_mul_comm V,
    normalizedTrace_gram, normalizedTrace_gram, Complex.ofReal_re, Complex.ofReal_re,
    ← hsNorm_star_mul_sq_trace] at he
  exact he

theorem norm_normalizedTrace_pairing_le {d : ℕ} [NeZero d] (X Y : CMatrix d) :
    ‖normalizedTrace (star X * Y)‖ ≤ hsNorm X * hsNorm Y := by
  simpa only [finiteMatrixHilbert_inner, finiteMatrixHilbert_norm] using
    norm_inner_le_norm (𝕜 := ℂ) (finiteMatrixHilbertEquiv d X) (finiteMatrixHilbertEquiv d Y)

theorem matrixOrthogonal_perturbed_pairing {d : ℕ} [NeZero d] (X Y U V : CMatrix d)
    (horth : normalizedTrace (star X * Y) = 0) :
    ‖normalizedTrace (star U * V)‖ ≤ hsNorm (U - X) * hsNorm V + hsNorm X * hsNorm (V - Y) := by
  have he : normalizedTrace (star U * V) = normalizedTrace (star (U - X) * V) +
      normalizedTrace (star X * (V - Y)) := by
    simp only [star_sub, sub_mul, mul_sub, normalizedTrace_sub, horth, sub_zero]; abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (norm_normalizedTrace_pairing_le _ _)
    (norm_normalizedTrace_pairing_le _ _))

theorem matrixOrthogonal_close_pairing_sq {d : ℕ} [NeZero d] (X Y U V : CMatrix d) (rho M : ℝ)
    (hrho : 0 ≤ rho) (hM : 0 ≤ M) (horth : normalizedTrace (star X * Y) = 0)
    (hX : hsNorm X ^ 2 ≤ M) (hV : hsNorm V ^ 2 ≤ M)
    (hUX : hsNorm (U - X) ^ 2 ≤ 4 * rho * M) (hVY : hsNorm (V - Y) ^ 2 ≤ 4 * rho * M) :
    ‖normalizedTrace (star U * V)‖ ^ 2 ≤ 16 * rho * M ^ 2 := by
  have he := matrixOrthogonal_perturbed_pairing X Y U V horth
  have hs := (sq_le_sq₀ (norm_nonneg _) (add_nonneg
    (mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _))
    (mul_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _)))).mpr he
  have h1 := mul_le_mul hUX hV (sq_nonneg (hsNorm V)) (by positivity : 0 ≤ 4 * rho * M)
  have h2 := mul_le_mul hX hVY (sq_nonneg (hsNorm (V - Y))) hM
  nlinarith [sq_nonneg (hsNorm (U - X) * hsNorm V - hsNorm X * hsNorm (V - Y))]

theorem matrix_sqrt_mono {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : Matrix κ κ ℂ} (hA : 0 ≤ A) (hAB : A ≤ B) : CFC.sqrt A ≤ CFC.sqrt B := by
  have hB : 0 ≤ B := hA.trans hAB
  set a := CFC.sqrt A
  set b := CFC.sqrt B
  have ha : 0 ≤ a := CFC.sqrt_nonneg A
  have hb : 0 ≤ b := CFC.sqrt_nonneg B
  have ha2 : a * a = A := CFC.sqrt_mul_sqrt_self A hA
  have hb2 : b * b = B := CFC.sqrt_mul_sqrt_self B hB
  have hT : (b - a).IsHermitian := hb.isSelfAdjoint.isHermitian.sub ha.isSelfAdjoint.isHermitian
  rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef, hT.posSemidef_iff_eigenvalues_nonneg]
  intro i
  change 0 ≤ hT.eigenvalues i
  by_contra hlt
  push_neg at hlt
  let v : κ → ℂ := (hT.eigenvectorBasis i).ofLp
  have hv_ne : v ≠ 0 := fun hz => by
    have hnorm := hT.eigenvectorBasis.orthonormal.1 i
    have hv0 : hT.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 hz
    rw [hv0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have heig : (b - a).mulVec v = ((hT.eigenvalues i : ℝ) : ℂ) • v :=
    hT.mulVec_eigenvectorBasis i
  have hdiff : B - A = b * (b - a) + (b - a) * a := by
    rw [← hb2, ← ha2]; noncomm_ring
  have h1 : star v ⬝ᵥ (b * (b - a)).mulVec v =
      ((hT.eigenvalues i : ℝ) : ℂ) * (star v ⬝ᵥ b.mulVec v) := by
    rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hTv' : star v ᵥ* (b - a) = star ((b - a).mulVec v) := by
    rw [Matrix.star_mulVec, hT.eq]
  have h2 : star v ⬝ᵥ ((b - a) * a).mulVec v =
      ((hT.eigenvalues i : ℝ) : ℂ) * (star v ⬝ᵥ a.mulVec v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hTv', heig, star_smul,
      Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul]
  have hBA_nonneg : 0 ≤ (star v ⬝ᵥ (B - A).mulVec v).re := by
    have hps := Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hAB))
    exact (Complex.nonneg_iff.mp (hps.2 v)).1
  have ha_nonneg : 0 ≤ (star v ⬝ᵥ a.mulVec v).re :=
    (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (Matrix.nonneg_iff_posSemidef.mp ha)).2 v)).1
  have hb_nonneg : 0 ≤ (star v ⬝ᵥ b.mulVec v).re :=
    (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (Matrix.nonneg_iff_posSemidef.mp hb)).2 v)).1
  have hsum : (star v ⬝ᵥ (B - A).mulVec v).re =
      hT.eigenvalues i * ((star v ⬝ᵥ b.mulVec v).re + (star v ⬝ᵥ a.mulVec v).re) := by
    rw [hdiff, Matrix.add_mulVec, dotProduct_add, h1, h2, Complex.add_re]
    simp [Complex.mul_re]
    ring
  have hzero_b : (star v ⬝ᵥ b.mulVec v).re = 0 := by nlinarith
  have hzero_a : (star v ⬝ᵥ a.mulVec v).re = 0 := by nlinarith
  have hkill : ∀ {M : Matrix κ κ ℂ}, 0 ≤ M → (star v ⬝ᵥ M.mulVec v).re = 0 → M.mulVec v = 0 := by
    intro M hM hz
    set c := CFC.sqrt M
    have hc : c.IsHermitian := (CFC.sqrt_nonneg M).isSelfAdjoint.isHermitian
    have hc2 : c * c = M := CFC.sqrt_mul_sqrt_self M hM
    have hdot : star (c.mulVec v) ⬝ᵥ c.mulVec v = star v ⬝ᵥ M.mulVec v := by
      rw [← hc2, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, hc.eq, ← Matrix.dotProduct_mulVec]
    have hsum0 : ∑ k, ‖c.mulVec v k‖ ^ 2 = 0 := by
      have hre : (star (c.mulVec v) ⬝ᵥ c.mulVec v).re = ∑ k, ‖c.mulVec v k‖ ^ 2 := by
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
          Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [← hre, hdot, hz]
    have hcv : c.mulVec v = 0 := by
      ext k
      have hk : ‖c.mulVec v k‖ ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun j => ‖c.mulVec v j‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
        linarith [sq_nonneg ‖c.mulVec v k‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)
    rw [← hc2, ← Matrix.mulVec_mulVec, hcv, Matrix.mulVec_zero]
  have hTv : (b - a).mulVec v = 0 := by
    rw [Matrix.sub_mulVec, hkill hb hzero_b, hkill ha hzero_a, sub_self]
  rw [hTv] at heig
  exact hv_ne ((smul_eq_zero.mp heig.symm).resolve_left (Complex.ofReal_ne_zero.mpr hlt.ne))

end ProjectionsAndPolar

end MIPStar.Connes.MatrixKit

namespace MIPStar.Connes.AltPort

export MatrixKit (
  realRightNormFactor realRightNormFactor_continuous realRightNormFactor_eq_one
  realRightNormFactor_square_bound cstarRightNormClamp cstarRightNormClamp_gram
  cstarRightNormClamp_norm_le cstarRightNormClamp_eq_self map_cstarRightNormClamp
  exists_cstar_exact_norm_lift
  matrix_spectral_complement_trace_le_closedLow
  hsNorm_commutator_mul_le hsNorm_unitary_commutator_star hsNorm_unitary_commutator_gram_le
  matrixPartialIsometry_norm_le_one matrixCoordinateEnergy_partialIsometry_initial_le
  normalizedTrace_pairing_smul exists_matrixHS_positive_rescaling
  normalizedTrace_selfAdjoint_real matrix_selfAdjoint_center
  hsNorm_selfAdjoint_add_I_smul_sq matrixCoordinateEnergy_selfAdjoint_add_I_smul
  hsNorm_center_selfAdjoint_add_I_smul_sq
  matrixTraceReal_projection_eq_zero_iff matrixTraceReal_projection_pos
  matrixProjection_rank_pos matrixProjection_trace_le_half_iff matrixProjection_rank_sub_lt
  rectHSNorm_rectAbs_commutator_sq_le matrixIntertwiningEnergy_rectAbs_le
  matrixCoordinateEnergy_projection_sum_sqrt_le
  matrixProjection_overlap_trace hsNorm_star_mul_sq_trace matrixPartialIsometries_overlap_mass
  norm_normalizedTrace_pairing_le matrixOrthogonal_perturbed_pairing
  matrixOrthogonal_close_pairing_sq matrix_sqrt_mono
)

end MIPStar.Connes.AltPort
