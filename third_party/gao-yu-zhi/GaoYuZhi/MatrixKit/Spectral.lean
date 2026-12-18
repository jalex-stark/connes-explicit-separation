/- MatrixKit: derived from Gao-Yu-Zhi, explicit-linear-system-game-formalization,
   https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization
   commit 714041680d5a7125d0f475d63241e433fce65713.  Rewritten against Mathlib by
   an AI agent with their files in view; many lines coincide with theirs.  Not
   independent work.  See third_party/gao-yu-zhi/README.md. -/
module

public import GaoYuZhi.MatrixKit.Basic
public import GaoYuZhi.MatrixKit.Markov
public import GaoYuZhi.MatrixKit.Projections
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# MatrixKit.Spectral

Mathlib-native proofs for finite-dimensional spectral cuts, half projections,
coarea and layer-cake formulas, spectral rounding, Hilbert–Schmidt CFC intertwiner
Lipschitz bounds, common spectral cuts, and family spectral coarea.
-/

@[expose] public section

namespace MIPStar.Connes.MatrixKit

open Finset MeasureTheory Set
open scoped BigOperators Matrix MatrixOrder ComplexOrder

/-! ## Scalar Step Functions, Coarea, & Interval Average -/

noncomputable def spectralStep (s x : ℝ) : ℝ := if s ≤ x then 1 else 0

theorem spectralStep_nonneg (s x : ℝ) : 0 ≤ spectralStep s x := by
  unfold spectralStep; split_ifs <;> norm_num

theorem spectralStep_sq (s x : ℝ) : spectralStep s x ^ 2 = spectralStep s x := by
  unfold spectralStep; split_ifs <;> norm_num

theorem spectralStep_sub_sq_eq_indicator (x y : ℝ) :
    (fun s : ℝ => (spectralStep s y - spectralStep s x) ^ 2) =
      (Ioc (min x y) (max x y)).indicator (fun _ => (1 : ℝ)) := by
  ext s
  simp only [Set.indicator_apply, Set.mem_Ioc, spectralStep]
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy]
    by_cases hsx : s ≤ x
    · have hsy : s ≤ y := hsx.trans hxy
      simp [hsx, hsy, not_lt.mpr hsx]
    · by_cases hsy : s ≤ y
      · simp [hsx, hsy, lt_of_not_ge hsx]
      · simp [hsx, hsy]
  · rw [min_eq_right hyx, max_eq_left hyx]
    by_cases hsy : s ≤ y
    · have hsx : s ≤ x := hsy.trans hyx
      simp [hsx, hsy, not_lt.mpr hsy]
    · by_cases hsx : s ≤ x
      · simp [hsx, hsy, lt_of_not_ge hsy]
      · simp [hsx, hsy]

theorem spectralStep_sq_sub_integrable (x y : ℝ) :
    Integrable (fun s => (spectralStep s y - spectralStep s x) ^ 2) := by
  rw [spectralStep_sub_sq_eq_indicator, integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (hs := measure_Ioc_lt_top.ne)

theorem spectralStep_sq_sub_integral (x y : ℝ) :
    (∫ s, (spectralStep s y - spectralStep s x) ^ 2) = |y - x| := by
  rw [spectralStep_sub_sq_eq_indicator, integral_indicator measurableSet_Ioc,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (min_le_max)]
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, min_eq_left hxy, abs_of_nonneg (sub_nonneg.mpr hxy)]
  · rw [max_eq_left hyx, min_eq_right hyx, abs_of_nonpos (sub_nonpos.mpr hyx)]; ring

theorem spectralStep_sq_sub_intervalIntegral_le (a b x y : ℝ) (hab : a ≤ b) :
    (∫ s in a..b, (spectralStep s y - spectralStep s x) ^ 2) ≤ |y - x| := by
  rw [intervalIntegral.integral_of_le hab, ← spectralStep_sq_sub_integral x y]
  exact setIntegral_le_integral (spectralStep_sq_sub_integrable x y)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)

theorem exists_le_intervalIntegral_average {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IntervalIntegrable f volume a b) :
    ∃ s ∈ Icc a b, f s ≤ (∫ t in a..b, f t) / (b - a) := by
  by_contra h
  push_neg at h
  have hgt : ∀ t ∈ Ioc a b, (∫ u in a..b, f u) / (b - a) < f t := fun t ht =>
    h t ⟨ht.1.le, ht.2⟩
  set c := (∫ t in a..b, f t) / (b - a)
  have hint : ∫ t in Ioc a b, (f t - c) = 0 := by
    rw [integral_sub hf.1 (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab.le,
      ← intervalIntegral.integral_of_le hab.le]
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    simp [c]; field_simp [hba]; ring
  have hpos : 0 < ∫ t in Ioc a b, (f t - c) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (fun t => f t - c) ∩ Ioc a b = Ioc a b := by
        ext t; simp only [Set.mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
        intro ht; exact sub_ne_zero.mpr (hgt t ht).ne'
      rw [hsupp, Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact sub_nonneg.mpr (hgt t ht).le
    · exact hf.1.sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  linarith

theorem weighted_abs_sum_sq_le {ι : Type*} [Fintype ι] (c z : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (∑ i, c i * |z i|) ^ 2 ≤ (∑ i, c i) * ∑ i, c i * z i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι)
    (fun i => Real.sqrt (c i)) (fun i => Real.sqrt (c i) * |z i|)
  have h1 : ∀ i, Real.sqrt (c i) * (Real.sqrt (c i) * |z i|) = c i * |z i| := fun i => by
    rw [← mul_assoc, Real.mul_self_sqrt (hc i)]
  have h2 : ∀ i, Real.sqrt (c i) ^ 2 = c i := fun i => Real.sq_sqrt (hc i)
  have h3 : ∀ i, (Real.sqrt (c i) * |z i|) ^ 2 = c i * z i ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hc i), sq_abs]
  simpa only [h1, h2, h3] using h

theorem weighted_spectralStep_coarea {ι : Type*} [Fintype ι] (a b : ℝ) (hab : a ≤ b)
    (c x y : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (∫ s in a..b, ∑ i, c i * (spectralStep s (y i) - spectralStep s (x i)) ^ 2) ≤
      Real.sqrt ((∑ i, c i) * ∑ i, c i * (y i - x i) ^ 2) := by
  have hint : ∀ i, IntervalIntegrable (fun s => c i * (spectralStep s (y i) - spectralStep s (x i)) ^ 2)
      volume a b := fun i =>
    ((spectralStep_sq_sub_integrable (x i) (y i)).intervalIntegrable).const_mul (c i)
  rw [intervalIntegral.integral_finset_sum fun i _ => hint i]
  calc ∑ i, ∫ s in a..b, c i * (spectralStep s (y i) - spectralStep s (x i)) ^ 2
      = ∑ i, c i * ∫ s in a..b, (spectralStep s (y i) - spectralStep s (x i)) ^ 2 := by
        refine sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
    _ ≤ ∑ i, c i * |y i - x i| :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (spectralStep_sq_sub_intervalIntegral_le a b (x i) (y i) hab) (hc i)
    _ ≤ Real.sqrt ((∑ i, c i) * ∑ i, c i * (y i - x i) ^ 2) :=
        Real.le_sqrt_of_sq_le (weighted_abs_sum_sq_le c (fun i => y i - x i) hc)

noncomputable def positiveSpectralStep (s x : ℝ) : ℝ :=
  (spectralStep s x - spectralStep s 0) ^ 2

theorem positiveSpectralStep_of_pos {s : ℝ} (hs : 0 < s) (x : ℝ) :
    positiveSpectralStep s x = spectralStep s x := by
  unfold positiveSpectralStep spectralStep
  rw [if_neg (not_le.mpr hs), sub_zero]
  split_ifs <;> norm_num

theorem positiveSpectralStep_of_nonpos {s x : ℝ} (hs : s ≤ 0) (hx : 0 ≤ x) :
    positiveSpectralStep s x = 0 := by
  unfold positiveSpectralStep spectralStep
  rw [if_pos (hs.trans hx), if_pos hs]; norm_num

theorem positiveSpectralStep_integrable (x : ℝ) : Integrable (fun s => positiveSpectralStep s x) :=
  spectralStep_sq_sub_integrable 0 x

theorem positiveSpectralStep_integral {x : ℝ} (hx : 0 ≤ x) :
    (∫ s, positiveSpectralStep s x) = x := by
  unfold positiveSpectralStep
  rw [spectralStep_sq_sub_integral 0 x, sub_zero, abs_of_nonneg hx]

theorem positiveSpectralStep_sub_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (s : ℝ) :
    (positiveSpectralStep s y - positiveSpectralStep s x) ^ 2 =
      (spectralStep s y - spectralStep s x) ^ 2 := by
  by_cases hs : 0 < s
  · rw [positiveSpectralStep_of_pos hs, positiveSpectralStep_of_pos hs]
  · have hle : s ≤ 0 := not_lt.mp hs
    rw [positiveSpectralStep_of_nonpos hle hy, positiveSpectralStep_of_nonpos hle hx,
      spectralStep, spectralStep, if_pos (hle.trans hy), if_pos (hle.trans hx)]
    norm_num

theorem positiveSpectralStep_sub_sq_integrable {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Integrable (fun s => (positiveSpectralStep s y - positiveSpectralStep s x) ^ 2) := by
  simp_rw [positiveSpectralStep_sub_sq_eq hx hy]
  exact spectralStep_sq_sub_integrable x y

theorem positiveSpectralStep_sub_sq_integral {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∫ s, (positiveSpectralStep s y - positiveSpectralStep s x) ^ 2) = |y - x| := by
  simp_rw [positiveSpectralStep_sub_sq_eq hx hy]
  exact spectralStep_sq_sub_integral x y

theorem spectralStep_square_integrableOn (x : ℝ) :
    IntegrableOn (fun s => spectralStep s (x ^ 2)) (Ioi (0 : ℝ)) := by
  have h : EqOn (fun s => spectralStep s (x ^ 2)) (fun s => positiveSpectralStep s (x ^ 2)) (Ioi 0) :=
    fun s hs => (positiveSpectralStep_of_pos hs _).symm
  exact (positiveSpectralStep_integrable (x ^ 2)).integrableOn.congr_fun h.symm measurableSet_Ioi

theorem spectralStep_square_integral (x : ℝ) :
    (∫ s in Ioi (0 : ℝ), spectralStep s (x ^ 2)) = x ^ 2 := by
  have h : EqOn (fun s => spectralStep s (x ^ 2)) (fun s => positiveSpectralStep s (x ^ 2)) (Ioi 0) :=
    fun s hs => (positiveSpectralStep_of_pos hs _).symm
  rw [setIntegral_congr_fun measurableSet_Ioi h]
  have hzero : ∫ s in (Ioi (0 : ℝ))ᶜ, positiveSpectralStep s (x ^ 2) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro s hs
    exact positiveSpectralStep_of_nonpos (not_lt.mp hs) (sq_nonneg x)
  have hadd := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi (positiveSpectralStep_integrable (x ^ 2))
  rw [hzero, add_zero, positiveSpectralStep_integral (sq_nonneg x)] at hadd
  exact hadd

/-! ## Core Matrix CFC & Spectral Projections -/

theorem mapStarProjection {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {P : A} (hP : IsStarProjection P) (φ : A ≃⋆ₐ[ℂ] A) : IsStarProjection (φ P) :=
  ⟨by show φ P * φ P = φ P; rw [← map_mul, hP.isIdempotentElem.eq],
   by show star (φ P) = φ P; rw [← map_star, hP.isSelfAdjoint.star_eq]⟩

section SpectralCore
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem matrix_cfc_conjugate_gen {X : Matrix ι ι ℂ} (hX : Matrix.IsHermitian X) (f : ℝ → ℝ) :
    cfc f X =
      hX.eigenvectorUnitary.val * Matrix.diagonal (fun i => (f (hX.eigenvalues i) : ℂ)) *
        star hX.eigenvectorUnitary.val := by
  rw [hX.cfc_eq]
  rfl

theorem matrix_cfc_conjugate {d : Nat} {X : CMatrix d} (hX : Matrix.IsHermitian X) (f : ℝ → ℝ) :
    cfc f X = matrixUnitaryConjugation hX.eigenvectorUnitary
      (Matrix.diagonal (fun i => (f (hX.eigenvalues i) : ℂ))) :=
  matrix_cfc_conjugate_gen hX f

theorem matrix_cfc_trace {d : Nat} {A : CMatrix d} (hA : Matrix.IsHermitian A) (f : ℝ → ℝ) :
    (normalizedTrace (cfc f A)).re = (∑ i, f (hA.eigenvalues i)) / (d : ℝ) := by
  rw [matrix_cfc_conjugate hA f, matrixUnitaryConjugation_trace, normalizedTrace_re,
    Matrix.trace_diagonal, Complex.re_sum]
  simp

theorem matrix_cfc_rank_le {A : Matrix ι ι ℂ} (hA : Matrix.IsHermitian A) (f : ℝ → ℝ)
    (hf : f 0 = 0) : (cfc f A).rank ≤ A.rank := by
  rw [matrix_cfc_conjugate_gen hA f]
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
    hmul2 _ hA.eigenvectorUnitary⁻¹, hmul1 _ hA.eigenvectorUnitary, Matrix.rank_diagonal,
    Fintype.card_subtype, matrix_rank_eq_nonzero_eigenvalue_card hA]
  apply Finset.card_le_card
  intro i hi
  simp only [mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro h0; exact hi (by simp [h0, hf])

noncomputable def matrixIntertwinerBasis (U : Matrix.unitaryGroup ι ℂ)
    (V : Matrix.unitaryGroup κ ℂ) (X : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  U⁻¹.val * X * V.val

theorem rectHSNorm_intertwiner_basis (r : Nat) (U : Matrix.unitaryGroup ι ℂ)
    (V : Matrix.unitaryGroup κ ℂ) (X : Matrix ι κ ℂ) :
    rectHSNorm r (matrixIntertwinerBasis U V X) = rectHSNorm r X :=
  rectHSNorm_two_unitaries r U⁻¹ V X

theorem rectHSNorm_cfc_intertwiner_sq (r : Nat) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B) (f g : ℝ → ℝ) (X : Matrix ι κ ℂ) :
    rectHSNorm r (cfc f A * X - X * cfc g B) ^ 2 =
      (∑ i, ∑ j, ‖matrixIntertwinerBasis hA.eigenvectorUnitary hB.eigenvectorUnitary X i j‖ ^ 2 *
        (f (hA.eigenvalues i) - g (hB.eigenvalues j)) ^ 2) / (r : ℝ) := by
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  let Y := matrixIntertwinerBasis U V X
  have hconj : U⁻¹.val * (cfc f A * X - X * cfc g B) * V.val =
      Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Y -
      Y * Matrix.diagonal (fun j => (g (hB.eigenvalues j) : ℂ)) := by
    rw [matrix_cfc_conjugate_gen hA f, matrix_cfc_conjugate_gen hB g]
    simp only [Y, matrixIntertwinerBasis, U, V, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    change star hA.eigenvectorUnitary.val *
        (hA.eigenvectorUnitary.val *
          (Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) *
            (star hA.eigenvectorUnitary.val * (X * hB.eigenvectorUnitary.val)))) -
      star hA.eigenvectorUnitary.val *
        (X * (hB.eigenvectorUnitary.val *
          (Matrix.diagonal (fun j => (g (hB.eigenvalues j) : ℂ)) *
            (star hB.eigenvectorUnitary.val * hB.eigenvectorUnitary.val)))) = _
    rw [← Matrix.mul_assoc (star hA.eigenvectorUnitary.val) hA.eigenvectorUnitary.val,
      hA.eigenvectorUnitary.prop.1, Matrix.one_mul, hB.eigenvectorUnitary.prop.1, Matrix.mul_one]
    rfl
  rw [← rectHSNorm_two_unitaries r U⁻¹ V, hconj, rectHSNorm_sq]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hentry : (Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * Y -
      Y * Matrix.diagonal (fun j => (g (hB.eigenvalues j) : ℂ))) i j =
      ((f (hA.eigenvalues i) - g (hB.eigenvalues j) : ℝ) : ℂ) * Y i j := by
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  rw [hentry, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]

theorem rectHSNorm_intertwiner_spectral_sq (r : Nat) {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B) (X : Matrix ι κ ℂ) :
    rectHSNorm r (A * X - X * B) ^ 2 =
      (∑ i, ∑ j, ‖matrixIntertwinerBasis hA.eigenvectorUnitary hB.eigenvectorUnitary X i j‖ ^ 2 *
        (hA.eigenvalues i - hB.eigenvalues j) ^ 2) / (r : ℝ) := by
  have h := rectHSNorm_cfc_intertwiner_sq r hA hB (fun x => x) (fun x => x) X
  rwa [cfc_id' ℝ A hA.isSelfAdjoint, cfc_id' ℝ B hB.isSelfAdjoint] at h

theorem rectHSNorm_cfc_intertwiner_le_of_spectral_bound (r : Nat)
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B) (f g : ℝ → ℝ)
    {L : ℝ} (hL : 0 ≤ L)
    (hfg : ∀ i j, |f (hA.eigenvalues i) - g (hB.eigenvalues j)| ≤ L * |hA.eigenvalues i - hB.eigenvalues j|)
    (X : Matrix ι κ ℂ) :
    rectHSNorm r (cfc f A * X - X * cfc g B) ≤ L * rectHSNorm r (A * X - X * B) := by
  have hsq : rectHSNorm r (cfc f A * X - X * cfc g B) ^ 2 ≤
      (L * rectHSNorm r (A * X - X * B)) ^ 2 := by
    rw [rectHSNorm_cfc_intertwiner_sq r hA hB, mul_pow, rectHSNorm_intertwiner_spectral_sq r hA hB,
      ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hpt := pow_le_pow_left₀ (abs_nonneg _) (hfg i j) 2
    rw [sq_abs, mul_pow, sq_abs] at hpt
    have hmul := mul_le_mul_of_nonneg_left hpt (sq_nonneg ‖matrixIntertwinerBasis hA.eigenvectorUnitary hB.eigenvectorUnitary X i j‖)
    linarith
  nlinarith [rectHSNorm_nonneg r (cfc f A * X - X * cfc g B), mul_nonneg hL (rectHSNorm_nonneg r (A * X - X * B))]

theorem rectHSNorm_cfc_abs_sub_le (r : Nat) {A B : Matrix ι ι ℂ}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B) :
    rectHSNorm r (cfc (abs : ℝ → ℝ) A - cfc (abs : ℝ → ℝ) B) ≤ rectHSNorm r (A - B) := by
  have h := rectHSNorm_cfc_intertwiner_le_of_spectral_bound r hA hB abs abs zero_le_one
    (fun i j => by rw [one_mul]; exact abs_abs_sub_abs_le _ _) 1
  simpa [mul_one, one_mul] using h

theorem matrix_cfc_intertwine {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B) (f : ℝ → ℝ)
    (X : Matrix ι κ ℂ) (hX : A * X = X * B) : cfc f A * X = X * cfc f B := by
  have h0 : rectHSNorm 1 (A * X - X * B) ^ 2 = 0 := by rw [hX, sub_self, rectHSNorm_zero]; ring
  rw [rectHSNorm_intertwiner_spectral_sq, Nat.cast_one, div_one] at h0
  have hpt0 : ∀ i j, ‖matrixIntertwinerBasis hA.eigenvectorUnitary hB.eigenvectorUnitary X i j‖ ^ 2 *
      (hA.eigenvalues i - hB.eigenvalues j) ^ 2 = 0 := by
    intro i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)).mp h0 i (mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)).mp hi j (mem_univ j)
  have hcfc0 : rectHSNorm 1 (cfc f A * X - X * cfc f B) ^ 2 = 0 := by
    rw [rectHSNorm_cfc_intertwiner_sq 1 hA hB, Nat.cast_one, div_one]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    rcases mul_eq_zero.mp (hpt0 i j) with hn | he
    · rw [hn, zero_mul]
    · have heq : hA.eigenvalues i = hB.eigenvalues j := sub_eq_zero.mp (sq_eq_zero_iff.mp he)
      rw [heq, sub_self, zero_pow two_ne_zero, mul_zero]
  exact sub_eq_zero.mp ((rectHSNorm_eq_zero_iff Nat.one_pos _).mp (sq_eq_zero_iff.mp hcfc0))

/-! ## Half Spectral Cut -/

noncomputable def matrixHalfProjection (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (spectralStep (1 / 2)) A

theorem matrixHalfProjection_isStarProjection (A : Matrix ι ι ℂ) :
    IsStarProjection (matrixHalfProjection A) := by
  refine ⟨?_, IsSelfAdjoint.cfc⟩
  show matrixHalfProjection A * matrixHalfProjection A = matrixHalfProjection A
  rw [matrixHalfProjection, ← cfc_mul _ _ A
    (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  apply cfc_congr; intro x _; exact (sq _).symm.trans (spectralStep_sq _ _)

theorem matrixHalfProjection_order_bounds {A : Matrix ι ι ℂ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) :
    matrixHalfProjection A - A ≤ (2 : ℝ) • (A - A * A) ∧
      A - matrixHalfProjection A ≤ (2 : ℝ) • (A - A * A) ∧
      A + matrixHalfProjection A - (2 : ℝ) • (A * matrixHalfProjection A) ≤
        (2 : ℝ) • (A - A * A) := by
  have hsa : IsSelfAdjoint A := hA0.isSelfAdjoint
  have hspec : ∀ x ∈ spectrum ℝ A, 0 ≤ x ∧ x ≤ 1 := fun x hx =>
    ⟨spectrum_nonneg_of_nonneg hA0 hx, (CFC.le_one_iff (R := ℝ) A hsa).mp hA1 x hx⟩
  have hvar : (2 : ℝ) • (A - A * A) = cfc (fun x : ℝ => 2 * (x - x * x)) A := by
    rw [cfc_const_mul 2 _ A (A.finite_real_spectrum.continuousOn _),
      cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
      cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ A hsa]
  have h1 : matrixHalfProjection A - A = cfc (fun x : ℝ => spectralStep (1 / 2) x - x) A := by
    rw [matrixHalfProjection, cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hsa]
  have h2 : A - matrixHalfProjection A = cfc (fun x : ℝ => x - spectralStep (1 / 2) x) A := by
    rw [matrixHalfProjection, cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hsa]
  have h3 : A + matrixHalfProjection A - (2 : ℝ) • (A * matrixHalfProjection A) =
      cfc (fun x : ℝ => x + spectralStep (1 / 2) x - 2 * (x * spectralStep (1 / 2) x)) A := by
    rw [matrixHalfProjection,
      cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
      cfc_add (a := A) _ _ (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
      cfc_const_mul 2 _ A (A.finite_real_spectrum.continuousOn _),
      cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ A hsa]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, hvar]
    exact cfc_mono (hf := A.finite_real_spectrum.continuousOn _)
      (hg := A.finite_real_spectrum.continuousOn _) fun x hx => by
        obtain ⟨hx0, hx1⟩ := hspec x hx
        unfold spectralStep; split_ifs with h <;> nlinarith
  · rw [h2, hvar]
    exact cfc_mono (hf := A.finite_real_spectrum.continuousOn _)
      (hg := A.finite_real_spectrum.continuousOn _) fun x hx => by
        obtain ⟨hx0, hx1⟩ := hspec x hx
        unfold spectralStep; split_ifs with h <;> nlinarith
  · rw [h3, hvar]
    exact cfc_mono (hf := A.finite_real_spectrum.continuousOn _)
      (hg := A.finite_real_spectrum.continuousOn _) fun x hx => by
        obtain ⟨hx0, hx1⟩ := hspec x hx
        unfold spectralStep; split_ifs with h <;> nlinarith

end SpectralCore

/-! ## Spectral Cuts, Closed Low Cut, Energy Weights, & Coarea on `CMatrix d` -/

section SpectralCuts
variable {d h : Nat}

noncomputable def matrixSpectralCut (X : CMatrix d) (s : ℝ) : CMatrix d :=
  cfc (spectralStep s) X

theorem matrixSpectralCut_isStarProjection {X : CMatrix d} (hX : Matrix.IsHermitian X) (s : ℝ) :
    IsStarProjection (matrixSpectralCut X s) := by
  refine ⟨?_, IsSelfAdjoint.cfc⟩
  show matrixSpectralCut X s * matrixSpectralCut X s = matrixSpectralCut X s
  rw [matrixSpectralCut, ← cfc_mul _ _ X
    (X.finite_real_spectrum.continuousOn _) (X.finite_real_spectrum.continuousOn _)]
  apply cfc_congr; intro x _; exact (sq _).symm.trans (spectralStep_sq _ _)

theorem matrixSpectralCut_rank_le {A : CMatrix d} (hA : Matrix.IsHermitian A) {s : ℝ} (hs : 0 < s) :
    (matrixSpectralCut A s).rank ≤ A.rank :=
  matrix_cfc_rank_le hA (spectralStep s) (by simp [spectralStep, not_le.mpr hs])

theorem matrixSpectralCut_le_scaled {A : CMatrix d} (hA0 : 0 ≤ A) {s : ℝ} (hs : 0 < s) :
    matrixSpectralCut A s ≤ s⁻¹ • A := by
  have hsa : IsSelfAdjoint A := hA0.isSelfAdjoint
  rw [matrixSpectralCut, show s⁻¹ • A = cfc (fun t : ℝ => s⁻¹ * t) A by
    rw [cfc_const_mul _ _ A (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hsa]]
  apply cfc_mono (hf := A.finite_real_spectrum.continuousOn _)
    (hg := A.finite_real_spectrum.continuousOn _)
  intro t ht
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA0 ht
  unfold spectralStep
  split_ifs with h
  · rw [← div_eq_inv_mul, one_le_div hs]; exact h
  · positivity

noncomputable def matrixClosedLowSpectralCut (A : CMatrix d) (s : ℝ) : CMatrix d :=
  cfc (fun t : ℝ => if 0 ≤ t ∧ t ≤ s then (1 : ℝ) else 0) A

theorem matrixClosedLowSpectralCut_isStarProjection (A : CMatrix d) (s : ℝ) :
    IsStarProjection (matrixClosedLowSpectralCut A s) := by
  refine ⟨?_, IsSelfAdjoint.cfc⟩
  show matrixClosedLowSpectralCut A s * matrixClosedLowSpectralCut A s = matrixClosedLowSpectralCut A s
  rw [matrixClosedLowSpectralCut, ← cfc_mul _ _ A
    (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  apply cfc_congr; intro x _; dsimp only; split_ifs <;> simp

theorem matrixClosedLowSpectralCut_mono (A : CMatrix d) {s t : ℝ} (hst : s ≤ t) :
    matrixClosedLowSpectralCut A s ≤ matrixClosedLowSpectralCut A t := by
  apply cfc_mono (hf := A.finite_real_spectrum.continuousOn _)
    (hg := A.finite_real_spectrum.continuousOn _)
  intro x _
  split_ifs with h1 h2 <;> try norm_num
  exfalso; exact h2 ⟨h1.1, h1.2.trans hst⟩

theorem matrix_spectral_complement_le_closedLow {A : CMatrix d} (hA : 0 ≤ A) (s : ℝ) :
    1 - matrixSpectralCut A s ≤ matrixClosedLowSpectralCut A s := by
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  rw [matrixSpectralCut, matrixClosedLowSpectralCut,
    show 1 - cfc (spectralStep s) A = cfc (fun t : ℝ => 1 - spectralStep s t) A by
      rw [cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
        cfc_const 1 A, map_one]]
  apply cfc_mono (hf := A.finite_real_spectrum.continuousOn _)
    (hg := A.finite_real_spectrum.continuousOn _)
  intro t ht
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hA ht
  unfold spectralStep
  by_cases hst : s ≤ t
  · simp [hst]; split_ifs <;> norm_num
  · have hts : t ≤ s := le_of_lt (not_le.mp hst)
    simp [hst, ht0, hts]

theorem matrixClosedLowSpectralCut_complement_le_square {S : CMatrix d} (hS : 0 ≤ S)
    {s : ℝ} (hs : 0 < s) :
    1 - matrixClosedLowSpectralCut S s ≤ (s⁻¹) ^ 2 • S ^ 2 := by
  have hsa : IsSelfAdjoint S := hS.isSelfAdjoint
  rw [matrixClosedLowSpectralCut,
    show 1 - cfc (fun t : ℝ => if 0 ≤ t ∧ t ≤ s then (1 : ℝ) else 0) S =
      cfc (fun t : ℝ => 1 - if 0 ≤ t ∧ t ≤ s then (1 : ℝ) else 0) S by
      rw [cfc_sub _ _ S (S.finite_real_spectrum.continuousOn _) (S.finite_real_spectrum.continuousOn _),
        cfc_const 1 S, map_one],
    show (s⁻¹) ^ 2 • S ^ 2 = cfc (fun t : ℝ => (s⁻¹) ^ 2 * t ^ 2) S by
      rw [cfc_const_mul _ _ S (S.finite_real_spectrum.continuousOn _)]
      congr 1
      have hsq : S ^ 2 = cfc (fun t : ℝ => t * t) S := by
        rw [cfc_mul _ _ S (S.finite_real_spectrum.continuousOn _) (S.finite_real_spectrum.continuousOn _),
          cfc_id' ℝ S hsa, sq]
      rw [hsq]
      exact cfc_congr fun t _ => (sq t).symm]
  apply cfc_mono (hf := S.finite_real_spectrum.continuousOn _)
    (hg := S.finite_real_spectrum.continuousOn _)
  intro t ht
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hS ht
  by_cases hts : t ≤ s
  · simp [ht0, hts]; positivity
  · have hst : s < t := not_le.mp hts
    simp only [ht0, hts, and_false, ↓reduceIte, sub_zero]
    rw [← mul_pow, inv_mul_eq_div]
    have h1 : 1 ≤ t / s := (one_le_div hs).mpr hst.le
    nlinarith

theorem matrix_spectral_rounding_posPart_cfc {A : CMatrix d} (hA : Matrix.IsHermitian A) (s : ℝ) :
    (A - matrixSpectralCut A s)⁺ = cfc (fun t : ℝ => max (t - spectralStep s t) 0) A := by
  have hsa : IsSelfAdjoint A := hA
  rw [matrix_posPart_eq_cfc, matrixSpectralCut,
    show A - cfc (spectralStep s) A = cfc (fun t : ℝ => t - spectralStep s t) A by
      rw [cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
        cfc_id' ℝ A hsa]]
  exact (cfc_comp (g := fun x : ℝ => max x 0) (f := fun t : ℝ => t - spectralStep s t) (a := A)
    (hg := by fun_prop) (hf := A.finite_real_spectrum.continuousOn _)).symm

theorem real_spectral_rounding_posPart_le_rank_weight {s x : ℝ} (hs : 0 ≤ s)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    max (x - spectralStep s x) 0 ≤ s * (if x = 0 then (0 : ℝ) else 1) := by
  by_cases hz : x = 0
  · subst hz; simp only [if_true, mul_zero]; unfold spectralStep; split_ifs <;> norm_num
  · rw [if_neg hz, mul_one]
    unfold spectralStep
    split_ifs with h
    · rw [max_eq_right (by linarith)]; exact hs
    · rw [sub_zero, max_eq_left hx0]; exact le_of_lt (not_le.mp h)

theorem matrix_spectral_rounding_posPart_trace_le_projection {A P : CMatrix d}
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hP : IsStarProjection P) (hrank : A.rank ≤ P.rank)
    {s : ℝ} (hs : 0 ≤ s) :
    (normalizedTrace (A - matrixSpectralCut A s)⁺).re ≤ s * (normalizedTrace P).re := by
  have hA : Matrix.IsHermitian A := hA0.isSelfAdjoint.isHermitian
  rw [matrix_spectral_rounding_posPart_cfc hA s, matrix_cfc_trace hA,
    matrixProjection_trace_eq_rank hP, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  have hle : (∑ i, max (hA.eigenvalues i - spectralStep s (hA.eigenvalues i)) 0) ≤
      s * (A.rank : ℝ) := by
    rw [matrix_rank_eq_nonzero_eigenvalue_sum hA, Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hmem : hA.eigenvalues i ∈ spectrum ℝ A := by
      rw [hA.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
    exact real_spectral_rounding_posPart_le_rank_weight hs
      (spectrum_nonneg_of_nonneg hA0 hmem)
      ((CFC.le_one_iff (R := ℝ) A hA.isSelfAdjoint).mp hA1 _ hmem)
  exact hle.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrank) hs)

theorem matrixSpectralCut_distance_le {X P : CMatrix d} (hX : Matrix.IsHermitian X)
    (hP : IsStarProjection P) (s : ℝ) (hs : s ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    hsNorm (matrixSpectralCut X s - P) ^ 2 ≤ 9 * hsNorm (X - P) ^ 2 := by
  let U := hX.eigenvectorUnitary
  let Q := matrixUnitaryConjugation U⁻¹ P
  have hQ : IsStarProjection Q := by
    refine ⟨?_, ?_⟩
    · show Q * Q = Q; rw [← matrixUnitaryConjugation_mul, hP.isIdempotentElem.eq]
    · show star Q = Q
      simp only [Q, matrixUnitaryConjugation_apply, star_mul, star_star, hP.isSelfAdjoint.star_eq,
        Matrix.mul_assoc]
  have h1 : hsNorm (matrixSpectralCut X s - P) ^ 2 =
      hsNorm (Matrix.diagonal (fun i => (spectralStep s (hX.eigenvalues i) : ℂ)) - Q) ^ 2 := by
    rw [← matrixUnitaryConjugation_hsNorm U⁻¹, map_sub, matrixSpectralCut,
      matrix_cfc_conjugate hX, matrixUnitaryConjugation_inv]
  have h2 : hsNorm (X - P) ^ 2 =
      hsNorm (Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) - Q) ^ 2 := by
    rw [← matrixUnitaryConjugation_hsNorm U⁻¹, map_sub]
    have hXdiag : matrixUnitaryConjugation U⁻¹ X = Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) := by
      have := hX.spectral_theorem
      conv_lhs => rw [this]
      exact matrixUnitaryConjugation_inv U _
    rw [hXdiag]
  rw [h1, h2, hsNorm_diagonal_sub_projection_sq _ hQ, hsNorm_diagonal_sub_projection_sq _ hQ,
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨hq0, hq1⟩ := matrixProjection_diagonal_bounds hQ i
  have hq0' : 0 ≤ 1 - (Q i i).re := sub_nonneg.mpr hq1
  unfold spectralStep
  split_ifs with h
  · have hx : (1 / 3 : ℝ) ≤ hX.eigenvalues i := hs.1.trans h
    have hx2 : 1 ≤ 9 * hX.eigenvalues i ^ 2 := by nlinarith
    nlinarith [hx2, hq0', hq0, sq_nonneg (1 - hX.eigenvalues i)]
  · have hx : hX.eigenvalues i ≤ 2 / 3 := (le_of_lt (not_le.mp h)).trans hs.2
    have hx2 : 1 ≤ 9 * (1 - hX.eigenvalues i) ^ 2 := by nlinarith
    nlinarith [hx2, hq0', hq0, sq_nonneg (hX.eigenvalues i)]

/-! ### Energy Weights, Spectral Coarea, & Family Coarea -/

noncomputable def matrixEigenbasisTuple {X : CMatrix d} (hX : Matrix.IsHermitian X)
    (U : Fin h → UnitaryMatrix d) : Fin h → UnitaryMatrix d :=
  fun r => hX.eigenvectorUnitary⁻¹ * U r * hX.eigenvectorUnitary

noncomputable def matrixEnergyWeight (U : Fin h → UnitaryMatrix d) (i j : Fin d) : ℝ :=
  lazyMarkovWeight h / (d : ℝ) * ∑ r, ‖(U r).val i j‖ ^ 2

theorem matrixEnergyWeight_nonneg (U : Fin h → UnitaryMatrix d) (i j : Fin d) :
    0 ≤ matrixEnergyWeight U i j :=
  mul_nonneg (div_nonneg (lazyMarkovWeight_nonneg h) (Nat.cast_nonneg d))
    (sum_nonneg fun _ _ => sq_nonneg _)

theorem matrixEnergyWeight_row_sum [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d) (i : Fin d) :
    ∑ j, matrixEnergyWeight U i j = (4 * (d : ℝ))⁻¹ := by
  simp only [matrixEnergyWeight, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrow : ∀ r : Fin h, ∑ j : Fin d, ‖(U r).val i j‖ ^ 2 = 1 := by
    intro r
    have h1 := congrFun (congrFun (U r).prop.2 i) i
    have hre := congrArg Complex.re h1
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hc := lazyMarkovWeight_mul_card h
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [div_mul_eq_mul_div, hc]
  field_simp

theorem matrixEnergyWeight_col_sum [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d) (j : Fin d) :
    ∑ i, matrixEnergyWeight U i j = (4 * (d : ℝ))⁻¹ := by
  simp only [matrixEnergyWeight, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol : ∀ r : Fin h, ∑ i : Fin d, ‖(U r).val i j‖ ^ 2 = 1 := by
    intro r
    have h1 := congrFun (congrFun (U r).prop.1 j) j
    have hre := congrArg Complex.re h1
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hcol, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hc := lazyMarkovWeight_mul_card h
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [div_mul_eq_mul_div, hc]
  field_simp

theorem matrixCoordinateEnergy_conjugate (V : UnitaryMatrix d) (U : Fin h → UnitaryMatrix d)
    (X : CMatrix d) :
    matrixCoordinateEnergy (fun j => V * U j * V⁻¹) (matrixUnitaryConjugation V X) =
      matrixCoordinateEnergy U X := by
  unfold matrixCoordinateEnergy
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have hcomm : (V * U j * V⁻¹).val * matrixUnitaryConjugation V X -
      matrixUnitaryConjugation V X * (V * U j * V⁻¹).val =
      matrixUnitaryConjugation V ((U j).val * X - X * (U j).val) := by
    change (V.val * (U j).val * star V.val) * (V.val * X * star V.val) -
      (V.val * X * star V.val) * (V.val * (U j).val * star V.val) =
      V.val * ((U j).val * X - X * (U j).val) * star V.val
    simp only [mul_sub, sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star V.val) V.val, V.prop.1, Matrix.one_mul,
      ← Matrix.mul_assoc (star V.val) V.val, V.prop.1, Matrix.one_mul]
  rw [hcomm, matrixUnitaryConjugation_hsNorm]

theorem matrixCoordinateEnergy_diagonal (U : Fin h → UnitaryMatrix d) (e : Fin d → ℝ) :
    matrixCoordinateEnergy U (Matrix.diagonal (fun i => (e i : ℂ))) =
      ∑ i, ∑ j, matrixEnergyWeight U i j * (e j - e i) ^ 2 := by
  unfold matrixCoordinateEnergy
  have hterm : ∀ r : Fin h,
      hsNorm ((U r).val * Matrix.diagonal (fun i => (e i : ℂ)) -
        Matrix.diagonal (fun i => (e i : ℂ)) * (U r).val) ^ 2 =
      (∑ i, ∑ j, ‖(U r).val i j‖ ^ 2 * (e j - e i) ^ 2) / (d : ℝ) := by
    intro r
    rw [hsNorm_sq]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hentry : ((U r).val * Matrix.diagonal (fun k => (e k : ℂ)) -
        Matrix.diagonal (fun k => (e k : ℂ)) * (U r).val) i j =
        ((e j - e i : ℝ) : ℂ) * (U r).val i j := by
      simp [Matrix.mul_diagonal, Matrix.diagonal_mul]; ring
    rw [hentry, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  simp_rw [hterm, ← Finset.sum_div, ← mul_div_assoc]
  rw [Finset.sum_comm]
  have hswap : ∀ i : Fin d,
      (∑ r : Fin h, ∑ j : Fin d, ‖(U r).val i j‖ ^ 2 * (e j - e i) ^ 2) =
        ∑ j : Fin d, (∑ r : Fin h, ‖(U r).val i j‖ ^ 2) * (e j - e i) ^ 2 := fun i => by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  simp_rw [hswap, Finset.mul_sum, Finset.sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold matrixEnergyWeight; ring

theorem normalizedTrace_diagonal_real (e : Fin d → ℝ) :
    (normalizedTrace (Matrix.diagonal (fun i => (e i : ℂ)))).re = (∑ i, e i) / (d : ℝ) := by
  rw [normalizedTrace_re, Matrix.trace_diagonal, Complex.re_sum]; simp

theorem normalizedTrace_eq_eigenvalue_sum {X : CMatrix d} (hX : Matrix.IsHermitian X) :
    (normalizedTrace X).re = (∑ i, hX.eigenvalues i) / (d : ℝ) := by
  have h := matrix_cfc_trace hX (fun x => x)
  rwa [cfc_id' ℝ X hX.isSelfAdjoint] at h

theorem matrixCoordinateEnergy_spectral {X : CMatrix d} (hX : Matrix.IsHermitian X)
    (U : Fin h → UnitaryMatrix d) :
    matrixCoordinateEnergy U X =
      ∑ i, ∑ j, matrixEnergyWeight (matrixEigenbasisTuple hX U) i j *
        (hX.eigenvalues j - hX.eigenvalues i) ^ 2 := by
  have hconj := matrixCoordinateEnergy_conjugate hX.eigenvectorUnitary⁻¹ U X
  have hdiag : matrixUnitaryConjugation hX.eigenvectorUnitary⁻¹ X =
      Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) := by
    have hspec : X = matrixUnitaryConjugation hX.eigenvectorUnitary
        (Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) := hX.spectral_theorem
    conv_lhs => arg 2; rw [hspec]
    exact matrixUnitaryConjugation_inv hX.eigenvectorUnitary _
  have hU : (fun j => hX.eigenvectorUnitary⁻¹ * U j * (hX.eigenvectorUnitary⁻¹)⁻¹) =
      matrixEigenbasisTuple hX U := by
    ext j; simp [matrixEigenbasisTuple]
  rw [← hconj, hU, hdiag, matrixCoordinateEnergy_diagonal]

theorem matrixSpectralCut_energy {X : CMatrix d} (hX : Matrix.IsHermitian X)
    (U : Fin h → UnitaryMatrix d) (s : ℝ) :
    matrixCoordinateEnergy U (matrixSpectralCut X s) =
      ∑ i, ∑ j, matrixEnergyWeight (matrixEigenbasisTuple hX U) i j *
        (spectralStep s (hX.eigenvalues j) - spectralStep s (hX.eigenvalues i)) ^ 2 := by
  have hconj := matrixCoordinateEnergy_conjugate hX.eigenvectorUnitary⁻¹ U (matrixSpectralCut X s)
  have hdiag : matrixUnitaryConjugation hX.eigenvectorUnitary⁻¹ (matrixSpectralCut X s) =
      Matrix.diagonal (fun i => (spectralStep s (hX.eigenvalues i) : ℂ)) := by
    rw [matrixSpectralCut, matrix_cfc_conjugate hX, matrixUnitaryConjugation_inv]
  have hU : (fun j => hX.eigenvectorUnitary⁻¹ * U j * (hX.eigenvectorUnitary⁻¹)⁻¹) =
      matrixEigenbasisTuple hX U := by
    ext j; simp [matrixEigenbasisTuple]
  rw [← hconj, hU, hdiag, matrixCoordinateEnergy_diagonal]

theorem matrixSpectralCut_energy_intervalIntegrable {X : CMatrix d} (hX : Matrix.IsHermitian X)
    (U : Fin h → UnitaryMatrix d) (a b : ℝ) :
    IntervalIntegrable (fun s => matrixCoordinateEnergy U (matrixSpectralCut X s)) volume a b := by
  have hfn : (fun s => matrixCoordinateEnergy U (matrixSpectralCut X s)) =
      ∑ i : Fin d, ∑ j : Fin d, fun s => matrixEnergyWeight (matrixEigenbasisTuple hX U) i j *
        (spectralStep s (hX.eigenvalues j) - spectralStep s (hX.eigenvalues i)) ^ 2 := by
    ext s; rw [matrixSpectralCut_energy hX U]; simp only [Finset.sum_apply]
  rw [hfn]
  apply IntervalIntegrable.sum; intro i _
  apply IntervalIntegrable.sum; intro j _
  exact ((spectralStep_sq_sub_integrable _ _).intervalIntegrable).const_mul _

theorem exists_matrixSpectralCut_energy_le [NeZero d] [NeZero h] {X : CMatrix d}
    (hX : Matrix.IsHermitian X) (U : Fin h → UnitaryMatrix d) (a b : ℝ) (hab : a < b) :
    ∃ s ∈ Icc a b, matrixCoordinateEnergy U (matrixSpectralCut X s) ≤
      Real.sqrt (matrixCoordinateEnergy U X) / (2 * (b - a)) := by
  obtain ⟨s, hs, hle⟩ := exists_le_intervalIntegral_average hab
    (matrixSpectralCut_energy_intervalIntegrable hX U a b)
  refine ⟨s, hs, hle.trans ?_⟩
  rw [show Real.sqrt (matrixCoordinateEnergy U X) / (2 * (b - a)) =
      (Real.sqrt (matrixCoordinateEnergy U X) / 2) / (b - a) by rw [div_div]]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hab.le)
  have hco := weighted_spectralStep_coarea (ι := Fin d × Fin d) a b hab.le
    (fun p => matrixEnergyWeight (matrixEigenbasisTuple hX U) p.1 p.2)
    (fun p => hX.eigenvalues p.1) (fun p => hX.eigenvalues p.2)
    (fun p => matrixEnergyWeight_nonneg _ _ _)
  have hwt : ∑ p : Fin d × Fin d, matrixEnergyWeight (matrixEigenbasisTuple hX U) p.1 p.2 = 1 / 4 := by
    rw [Fintype.sum_prod_type]
    simp_rw [matrixEnergyWeight_row_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    field_simp
  simp only [Fintype.sum_prod_type] at hco
  rw [show (fun s => matrixCoordinateEnergy U (matrixSpectralCut X s)) =
      fun s => ∑ i, ∑ j, matrixEnergyWeight (matrixEigenbasisTuple hX U) i j *
        (spectralStep s (hX.eigenvalues j) - spectralStep s (hX.eigenvalues i)) ^ 2 by
      ext t; exact matrixSpectralCut_energy hX U t]
  rw [← matrixCoordinateEnergy_spectral hX U] at hco
  rw [show (∑ x, ∑ y, matrixEnergyWeight (matrixEigenbasisTuple hX U) x y) = 1 / 4 by
    simpa [Fintype.sum_prod_type] using hwt] at hco
  calc ∫ t in a..b, ∑ i, ∑ j, matrixEnergyWeight (matrixEigenbasisTuple hX U) i j *
        (spectralStep t (hX.eigenvalues j) - spectralStep t (hX.eigenvalues i)) ^ 2
      ≤ Real.sqrt ((1 / 4 : ℝ) * matrixCoordinateEnergy U X) := hco
    _ = Real.sqrt (matrixCoordinateEnergy U X) / 2 := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
          show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
            rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring

theorem matrixFamilySpectralCut_energy_intervalIntegrable {ι : Type*} [Fintype ι]
    (X : ι → CMatrix d) (hX : ∀ k, Matrix.IsHermitian (X k))
    (U : Fin h → UnitaryMatrix d) (a b : ℝ) :
    IntervalIntegrable (fun s => ∑ k, matrixCoordinateEnergy U (matrixSpectralCut (X k) s))
      volume a b := by
  have hfn : (fun s => ∑ k, matrixCoordinateEnergy U (matrixSpectralCut (X k) s)) =
      ∑ k, fun s => matrixCoordinateEnergy U (matrixSpectralCut (X k) s) := by
    ext s; simp only [Finset.sum_apply]
  rw [hfn]
  exact IntervalIntegrable.sum _ fun k _ => matrixSpectralCut_energy_intervalIntegrable (hX k) U a b

theorem exists_matrixFamilySpectralCut_energy_le [NeZero d] [NeZero h] {ι : Type*} [Fintype ι]
    (X : ι → CMatrix d) (hX : ∀ k, (X k).PosSemidef) (U : Fin h → UnitaryMatrix d)
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ s ∈ Icc a b,
      (∑ k, matrixCoordinateEnergy U (matrixSpectralCut (X k) s)) ≤
        Real.sqrt (((∑ k, (normalizedTrace (X k)).re) / (2 * a)) *
          ∑ k, matrixCoordinateEnergy U (X k)) / (b - a) := by
  have hH : ∀ k, Matrix.IsHermitian (X k) := fun k => (hX k).isHermitian
  obtain ⟨s, hs, hle⟩ := exists_le_intervalIntegral_average hab
    (matrixFamilySpectralCut_energy_intervalIntegrable X hH U a b)
  refine ⟨s, hs, hle.trans (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hab.le))⟩
  -- Only pairs (k, i, j) with max(λ_i, λ_j) ≥ a contribute on [a, b]!
  let active (k : ι) (i j : Fin d) : Prop := a ≤ (hH k).eigenvalues i ∨ a ≤ (hH k).eigenvalues j
  let w (p : ι × Fin d × Fin d) : ℝ :=
    if active p.1 p.2.1 p.2.2 then
      matrixEnergyWeight (matrixEigenbasisTuple (hH p.1) U) p.2.1 p.2.2
    else 0
  have hw0 : ∀ p, 0 ≤ w p := fun p => by
    unfold w; split_ifs
    · exact matrixEnergyWeight_nonneg _ _ _
    · exact le_rfl
  have hco := weighted_spectralStep_coarea (ι := ι × Fin d × Fin d) a b hab.le w
    (fun p => (hH p.1).eigenvalues p.2.1) (fun p => (hH p.1).eigenvalues p.2.2) hw0
  have hEqOn : ∀ t ∈ Icc a b,
      (∑ k, matrixCoordinateEnergy U (matrixSpectralCut (X k) t)) =
      ∑ p : ι × Fin d × Fin d, w p *
        (spectralStep t ((hH p.1).eigenvalues p.2.2) - spectralStep t ((hH p.1).eigenvalues p.2.1)) ^ 2 := by
    intro t ht
    simp_rw [matrixSpectralCut_energy (hH _) U t, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold w active
    by_cases hact : a ≤ (hH k).eigenvalues i ∨ a ≤ (hH k).eigenvalues j
    · simp [hact]
    · push_neg at hact
      have hti : ¬t ≤ (hH k).eigenvalues i := not_le.mpr (lt_of_lt_of_le hact.1 ht.1)
      have htj : ¬t ≤ (hH k).eigenvalues j := not_le.mpr (lt_of_lt_of_le hact.2 ht.1)
      simp [spectralStep, hti, htj, not_le.mpr hact.1, not_le.mpr hact.2]
  have hint_eq : (∫ t in a..b, ∑ k, matrixCoordinateEnergy U (matrixSpectralCut (X k) t)) =
      ∫ t in a..b, ∑ p : ι × Fin d × Fin d, w p *
        (spectralStep t ((hH p.1).eigenvalues p.2.2) - spectralStep t ((hH p.1).eigenvalues p.2.1)) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab.le] at ht
    exact hEqOn t ht
  have hw_sum : (∑ p : ι × Fin d × Fin d, w p) ≤ (∑ k, (normalizedTrace (X k)).re) / (2 * a) := by
    rw [Fintype.sum_prod_type]
    have hpt : ∀ k : ι,
        (∑ p : Fin d × Fin d, w (k, p)) ≤ (normalizedTrace (X k)).re / (2 * a) := by
      intro k
      rw [Fintype.sum_prod_type]
      have hsub : ∀ i j : Fin d, w (k, i, j) ≤
          matrixEnergyWeight (matrixEigenbasisTuple (hH k) U) i j *
            ((hH k).eigenvalues i / a + (hH k).eigenvalues j / a) := by
        intro i j
        have hi0 : 0 ≤ (hH k).eigenvalues i := (hX k).eigenvalues_nonneg i
        have hj0 : 0 ≤ (hH k).eigenvalues j := (hX k).eigenvalues_nonneg j
        have hm0 : 0 ≤ matrixEnergyWeight (matrixEigenbasisTuple (hH k) U) i j :=
          matrixEnergyWeight_nonneg _ _ _
        unfold w active
        split_ifs with hact
        · have hge1 : 1 ≤ (hH k).eigenvalues i / a + (hH k).eigenvalues j / a := by
            rcases hact with h1 | h2
            · have := (one_le_div ha).mpr h1; linarith [div_nonneg hj0 ha.le]
            · have := (one_le_div ha).mpr h2; linarith [div_nonneg hi0 ha.le]
          nlinarith
        · exact mul_nonneg hm0 (add_nonneg (div_nonneg hi0 ha.le) (div_nonneg hj0 ha.le))
      calc ∑ i, ∑ j, w (k, i, j)
          ≤ ∑ i, ∑ j, matrixEnergyWeight (matrixEigenbasisTuple (hH k) U) i j *
              ((hH k).eigenvalues i / a + (hH k).eigenvalues j / a) :=
            sum_le_sum fun i _ => sum_le_sum fun j _ => hsub i j
        _ = (∑ i, (∑ j, matrixEnergyWeight (matrixEigenbasisTuple (hH k) U) i j) *
              ((hH k).eigenvalues i / a)) +
            (∑ j, (∑ i, matrixEnergyWeight (matrixEigenbasisTuple (hH k) U) i j) *
              ((hH k).eigenvalues j / a)) := by
            simp_rw [mul_add, sum_add_distrib, ← Finset.sum_mul]
            congr 1; rw [Finset.sum_comm]; refine sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        _ = (normalizedTrace (X k)).re / (2 * a) := by
            simp_rw [matrixEnergyWeight_row_sum, matrixEnergyWeight_col_sum, ← Finset.mul_sum,
              ← Finset.sum_div, normalizedTrace_eq_eigenvalue_sum (hH k)]
            have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
            field_simp [ha.ne', hd]; ring
    rw [Finset.sum_div]
    exact sum_le_sum fun k _ => hpt k
  have hE_le : (∑ p : ι × Fin d × Fin d, w p * ((hH p.1).eigenvalues p.2.2 - (hH p.1).eigenvalues p.2.1) ^ 2) ≤
      ∑ k, matrixCoordinateEnergy U (X k) := by
    simp_rw [matrixCoordinateEnergy_spectral (hH _) U, Fintype.sum_prod_type]
    refine sum_le_sum fun k _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold w; split_ifs
    · exact le_rfl
    · exact matrixEnergyWeight_nonneg _ _ _
  rw [hint_eq]
  refine hco.trans (Real.sqrt_le_sqrt ?_)
  exact mul_le_mul hw_sum hE_le
    (sum_nonneg fun p _ => mul_nonneg (hw0 p) (sq_nonneg _))
    (div_nonneg (sum_nonneg fun k _ => (Complex.nonneg_iff.mp (normalizedTrace_nonneg _
      (Matrix.nonneg_iff_posSemidef.mpr (hX k)))).1) (by positivity))

/-! ## Square Spectral Cut, Layer Cake, & Common Spectral Cut -/

noncomputable def matrixSquareSpectralCut {d : Nat} (A : CMatrix d) (s : ℝ) : CMatrix d :=
  cfc (fun t : ℝ => spectralStep s (t ^ 2)) A

theorem matrixSquareSpectralCut_isStarProjection {d : Nat} {A : CMatrix d}
    (hA : Matrix.IsHermitian A) (s : ℝ) : IsStarProjection (matrixSquareSpectralCut A s) := by
  refine ⟨?_, IsSelfAdjoint.cfc⟩
  show matrixSquareSpectralCut A s * matrixSquareSpectralCut A s = matrixSquareSpectralCut A s
  rw [matrixSquareSpectralCut, ← cfc_mul _ _ A
    (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  apply cfc_congr; intro x _; exact (sq _).symm.trans (spectralStep_sq _ _)

theorem matrixSquareSpectralCut_intertwiner_integrable {d e : Nat}
    {A : CMatrix d} {B : CMatrix e} (hA : Matrix.IsHermitian A) (hB : Matrix.IsHermitian B)
    (X : Matrix (Fin d) (Fin e) ℂ) :
    Integrable (fun s => rectHSNorm 1 (matrixSquareSpectralCut A s * X - X * matrixSquareSpectralCut B s) ^ 2) := by
  simp_rw [matrixSquareSpectralCut, rectHSNorm_cfc_intertwiner_sq 1 hA hB, Nat.cast_one, div_one]
  apply integrable_finset_sum; intro i _
  apply integrable_finset_sum; intro j _
  exact (spectralStep_sq_sub_integrable _ _).const_mul _

theorem matrixSquareSpectralCut_unitary_coarea {d : Nat} {A : CMatrix d}
    (hA : Matrix.IsHermitian A) (U : UnitaryMatrix d) :
    (∫ s, rectHSNorm 1 (matrixSquareSpectralCut A s * U.val - U.val * matrixSquareSpectralCut A s) ^ 2) ≤
      2 * rectHSNorm 1 A * rectHSNorm 1 (A * U.val - U.val * A) := by
  let Y := matrixIntertwinerBasis hA.eigenvectorUnitary hA.eigenvectorUnitary U.val
  have hEq : (fun s => rectHSNorm 1 (matrixSquareSpectralCut A s * U.val - U.val * matrixSquareSpectralCut A s) ^ 2) =
      fun s => ∑ i, ∑ j, ‖Y i j‖ ^ 2 *
        (spectralStep s (hA.eigenvalues i ^ 2) - spectralStep s (hA.eigenvalues j ^ 2)) ^ 2 := by
    ext s
    rw [matrixSquareSpectralCut, rectHSNorm_cfc_intertwiner_sq 1 hA hA, Nat.cast_one, div_one]
  rw [hEq, integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (spectralStep_sq_sub_integrable _ _).const_mul _]
  have hsum : (∑ i, ∫ s, ∑ j, ‖Y i j‖ ^ 2 *
      (spectralStep s (hA.eigenvalues i ^ 2) - spectralStep s (hA.eigenvalues j ^ 2)) ^ 2) =
      ∑ i, ∑ j, ‖Y i j‖ ^ 2 * |hA.eigenvalues i ^ 2 - hA.eigenvalues j ^ 2| := by
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => (spectralStep_sq_sub_integrable _ _).const_mul _]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, spectralStep_sq_sub_integral, abs_sub_comm]
  rw [hsum]
  -- |λ_i² - λ_j²| = |λ_i + λ_j| * |λ_i - λ_j| ≤ (|λ_i| + |λ_j|) * |λ_i - λ_j|
  have hcs : (∑ i, ∑ j, ‖Y i j‖ ^ 2 * |hA.eigenvalues i ^ 2 - hA.eigenvalues j ^ 2|) ≤
      Real.sqrt ((∑ i, ∑ j, ‖Y i j‖ ^ 2 * (|hA.eigenvalues i| + |hA.eigenvalues j|) ^ 2) *
        (∑ i, ∑ j, ‖Y i j‖ ^ 2 * (hA.eigenvalues i - hA.eigenvalues j) ^ 2)) := by
    have hpt : ∀ i j, ‖Y i j‖ ^ 2 * |hA.eigenvalues i ^ 2 - hA.eigenvalues j ^ 2| ≤
        (‖Y i j‖ * (|hA.eigenvalues i| + |hA.eigenvalues j|)) *
        (‖Y i j‖ * |hA.eigenvalues i - hA.eigenvalues j|) := by
      intro i j
      have hfac : |hA.eigenvalues i ^ 2 - hA.eigenvalues j ^ 2| =
          |hA.eigenvalues i + hA.eigenvalues j| * |hA.eigenvalues i - hA.eigenvalues j| := by
        rw [← abs_mul]; congr 1; ring
      have htri : |hA.eigenvalues i + hA.eigenvalues j| ≤ |hA.eigenvalues i| + |hA.eigenvalues j| :=
        abs_add_le _ _
      rw [hfac]
      have hmul := mul_le_mul_of_nonneg_right htri (abs_nonneg (hA.eigenvalues i - hA.eigenvalues j))
      have hmul2 := mul_le_mul_of_nonneg_left hmul (sq_nonneg ‖Y i j‖)
      linarith
    calc ∑ i, ∑ j, ‖Y i j‖ ^ 2 * |hA.eigenvalues i ^ 2 - hA.eigenvalues j ^ 2|
        ≤ ∑ p : Fin d × Fin d,
            (‖Y p.1 p.2‖ * (|hA.eigenvalues p.1| + |hA.eigenvalues p.2|)) *
            (‖Y p.1 p.2‖ * |hA.eigenvalues p.1 - hA.eigenvalues p.2|) := by
          rw [Fintype.sum_prod_type]
          exact sum_le_sum fun i _ => sum_le_sum fun j _ => hpt i j
      _ ≤ Real.sqrt ((∑ p : Fin d × Fin d, (‖Y p.1 p.2‖ * (|hA.eigenvalues p.1| + |hA.eigenvalues p.2|)) ^ 2) *
            (∑ p : Fin d × Fin d, (‖Y p.1 p.2‖ * |hA.eigenvalues p.1 - hA.eigenvalues p.2|) ^ 2)) :=
          Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
      _ = _ := by
          simp only [Fintype.sum_prod_type, mul_pow, sq_abs]
  have hY_unit : Y ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    (hA.eigenvectorUnitary⁻¹ * U * hA.eigenvectorUnitary).prop
  have hYrow : ∀ i : Fin d, ∑ j : Fin d, ‖Y i j‖ ^ 2 = 1 := fun i => by
    have h1 := congrArg Complex.re (congrFun (congrFun hY_unit.2 i) i)
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, Complex.re_sum, Complex.one_re] at h1
    rw [← h1]; refine sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hYcol : ∀ j : Fin d, ∑ i : Fin d, ‖Y i j‖ ^ 2 = 1 := fun j => by
    have h1 := congrArg Complex.re (congrFun (congrFun hY_unit.1 j) j)
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, Complex.re_sum, Complex.one_re] at h1
    rw [← h1]; refine sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hA2 : rectHSNorm 1 A ^ 2 = ∑ i, hA.eigenvalues i ^ 2 := by
    have h1 : rectHSNorm 1 A ^ 2 = rectHSNorm 1 (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))) ^ 2 := by
      have hspec : A = hA.eigenvectorUnitary.val *
          Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * (hA.eigenvectorUnitary⁻¹).val :=
        hA.spectral_theorem
      conv_lhs => rw [hspec]
      rw [rectHSNorm_two_unitaries 1 hA.eigenvectorUnitary hA.eigenvectorUnitary⁻¹]
    rw [h1, rectHSNorm_sq, Nat.cast_one, div_one]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hmass : (∑ i, ∑ j, ‖Y i j‖ ^ 2 * (|hA.eigenvalues i| + |hA.eigenvalues j|) ^ 2) ≤
      4 * rectHSNorm 1 A ^ 2 := by
    have hpt : ∀ i j, ‖Y i j‖ ^ 2 * (|hA.eigenvalues i| + |hA.eigenvalues j|) ^ 2 ≤
        2 * (‖Y i j‖ ^ 2 * hA.eigenvalues i ^ 2 + ‖Y i j‖ ^ 2 * hA.eigenvalues j ^ 2) := fun i j => by
      have : (|hA.eigenvalues i| + |hA.eigenvalues j|) ^ 2 ≤ 2 * (hA.eigenvalues i ^ 2 + hA.eigenvalues j ^ 2) := by
        nlinarith [sq_nonneg (|hA.eigenvalues i| - |hA.eigenvalues j|), sq_abs (hA.eigenvalues i),
          sq_abs (hA.eigenvalues j)]
      nlinarith [sq_nonneg ‖Y i j‖]
    calc ∑ i, ∑ j, ‖Y i j‖ ^ 2 * (|hA.eigenvalues i| + |hA.eigenvalues j|) ^ 2
        ≤ ∑ i, ∑ j, 2 * (‖Y i j‖ ^ 2 * hA.eigenvalues i ^ 2 + ‖Y i j‖ ^ 2 * hA.eigenvalues j ^ 2) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => hpt i j
      _ = 2 * ((∑ i, (∑ j, ‖Y i j‖ ^ 2) * hA.eigenvalues i ^ 2) +
            (∑ j, (∑ i, ‖Y i j‖ ^ 2) * hA.eigenvalues j ^ 2)) := by
          simp_rw [← Finset.mul_sum, sum_add_distrib, ← Finset.sum_mul]
          congr 2; rw [Finset.sum_comm]; refine sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = 4 * rectHSNorm 1 A ^ 2 := by
          simp_rw [hYrow, hYcol, one_mul, hA2]; ring
  have hcomm : (∑ i, ∑ j, ‖Y i j‖ ^ 2 * (hA.eigenvalues i - hA.eigenvalues j) ^ 2) =
      rectHSNorm 1 (A * U.val - U.val * A) ^ 2 := by
    have := rectHSNorm_intertwiner_spectral_sq 1 hA hA U.val
    simpa only [Nat.cast_one, div_one] using this.symm
  calc ∑ i, ∑ j, ‖Y i j‖ ^ 2 * |hA.eigenvalues i ^ 2 - hA.eigenvalues j ^ 2|
      ≤ Real.sqrt ((∑ i, ∑ j, ‖Y i j‖ ^ 2 * (|hA.eigenvalues i| + |hA.eigenvalues j|) ^ 2) *
          rectHSNorm 1 (A * U.val - U.val * A) ^ 2) := by rw [← hcomm]; exact hcs
    _ ≤ Real.sqrt ((4 * rectHSNorm 1 A ^ 2) * rectHSNorm 1 (A * U.val - U.val * A) ^ 2) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmass (sq_nonneg _))
    _ = 2 * rectHSNorm 1 A * rectHSNorm 1 (A * U.val - U.val * A) := by
        rw [show (4 * rectHSNorm 1 A ^ 2) * rectHSNorm 1 (A * U.val - U.val * A) ^ 2 =
            (2 * rectHSNorm 1 A * rectHSNorm 1 (A * U.val - U.val * A)) ^ 2 by ring,
          Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (rectHSNorm_nonneg 1 A))
            (rectHSNorm_nonneg 1 _))]

theorem matrixSquareSpectralCut_weighted_eq {d e : Nat} {A : CMatrix d}
    (hA : Matrix.IsHermitian A) (R : Matrix (Fin e) (Fin d) ℂ) (s : ℝ) :
    rectHSNorm 1 (R * matrixSquareSpectralCut A s) ^ 2 =
      ∑ j : Fin d, (∑ i : Fin e, ‖(R * hA.eigenvectorUnitary.val) i j‖ ^ 2) *
        spectralStep s (hA.eigenvalues j ^ 2) := by
  rw [matrixSquareSpectralCut, matrix_cfc_conjugate_gen hA]
  have h1 : rectHSNorm 1 (R * (hA.eigenvectorUnitary.val *
      Matrix.diagonal (fun j => (spectralStep s (hA.eigenvalues j ^ 2) : ℂ)) *
      star hA.eigenvectorUnitary.val)) =
      rectHSNorm 1 ((R * hA.eigenvectorUnitary.val) *
        Matrix.diagonal (fun j => (spectralStep s (hA.eigenvalues j ^ 2) : ℂ))) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact rectHSNorm_mul_unitary 1 _ (star hA.eigenvectorUnitary)
  rw [h1, rectHSNorm_sq, Nat.cast_one, div_one, Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    spectralStep_sq]

theorem matrixSquareSpectralCut_weighted_integrableOn {d e : Nat} {A : CMatrix d}
    (hA : Matrix.IsHermitian A) (R : Matrix (Fin e) (Fin d) ℂ) :
    IntegrableOn (fun s => rectHSNorm 1 (R * matrixSquareSpectralCut A s) ^ 2) (Ioi (0 : ℝ)) := by
  simp_rw [matrixSquareSpectralCut_weighted_eq hA R]
  exact integrable_finset_sum _ fun j _ => (spectralStep_square_integrableOn _).const_mul _

theorem matrixSquareSpectralCut_weighted_integral {d e : Nat} {A : CMatrix d}
    (hA : Matrix.IsHermitian A) (R : Matrix (Fin e) (Fin d) ℂ) :
    (∫ s in Ioi (0 : ℝ), rectHSNorm 1 (R * matrixSquareSpectralCut A s) ^ 2) =
      rectHSNorm 1 (R * A) ^ 2 := by
  simp_rw [matrixSquareSpectralCut_weighted_eq hA R]
  rw [integral_finset_sum _ fun j _ => (spectralStep_square_integrableOn _).const_mul _]
  have hsum : (∑ j : Fin d, ∫ s in Ioi (0 : ℝ),
      (∑ i : Fin e, ‖(R * hA.eigenvectorUnitary.val) i j‖ ^ 2) * spectralStep s (hA.eigenvalues j ^ 2)) =
      ∑ j : Fin d, (∑ i : Fin e, ‖(R * hA.eigenvectorUnitary.val) i j‖ ^ 2) * hA.eigenvalues j ^ 2 := by
    refine sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, spectralStep_square_integral]
  rw [hsum]
  have hRA : rectHSNorm 1 (R * A) =
      rectHSNorm 1 ((R * hA.eigenvectorUnitary.val) *
        Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ))) := by
    have hspec : A = hA.eigenvectorUnitary.val *
        Matrix.diagonal (fun j => (hA.eigenvalues j : ℂ)) * (hA.eigenvectorUnitary⁻¹).val :=
      hA.spectral_theorem
    conv_lhs => rw [hspec]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact rectHSNorm_mul_unitary 1 _ hA.eigenvectorUnitary⁻¹
  rw [hRA, rectHSNorm_sq, Nat.cast_one, div_one, Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem matrixSquareSpectralCut_mass_integral {d : Nat} {A : CMatrix d}
    (hA : Matrix.IsHermitian A) :
    (∫ s in Ioi (0 : ℝ), rectHSNorm 1 (matrixSquareSpectralCut A s) ^ 2) =
      rectHSNorm 1 A ^ 2 := by
  simpa only [one_mul] using matrixSquareSpectralCut_weighted_integral hA (1 : CMatrix d)

noncomputable def matrixCutError {I L : Type*} [Fintype I] [Fintype L]
    (U : I → UnitaryMatrix d) (R : L → CMatrix d) (P : CMatrix d) : ℝ :=
  (∑ i, rectHSNorm 1 (P * (U i).val - (U i).val * P) ^ 2) +
    ∑ j, rectHSNorm 1 (R j * P) ^ 2

theorem matrixCutError_nonneg {I L : Type*} [Fintype I] [Fintype L]
    (U : I → UnitaryMatrix d) (R : L → CMatrix d) (P : CMatrix d) :
    0 ≤ matrixCutError U R P :=
  add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem matrixSquareSpectralCut_error_integrableOn {I L : Type*} [Fintype I] [Fintype L]
    {A : CMatrix d} (hA : Matrix.IsHermitian A)
    (U : I → UnitaryMatrix d) (R : L → CMatrix d) :
    IntegrableOn (fun s => matrixCutError U R (matrixSquareSpectralCut A s)) (Ioi (0 : ℝ)) := by
  unfold matrixCutError
  exact (integrable_finset_sum _ fun i _ =>
      (matrixSquareSpectralCut_intertwiner_integrable hA hA (U i).val).integrableOn).add
    (integrable_finset_sum _ fun j _ =>
      matrixSquareSpectralCut_weighted_integrableOn hA (R j))

theorem matrixSquareSpectralCut_error_integral_le {I L : Type*} [Fintype I] [Fintype L]
    {A : CMatrix d} (hA : Matrix.IsHermitian A)
    (U : I → UnitaryMatrix d) (R : L → CMatrix d) :
    (∫ s in Ioi (0 : ℝ), matrixCutError U R (matrixSquareSpectralCut A s)) ≤
      2 * rectHSNorm 1 A * (∑ i, rectHSNorm 1 (A * (U i).val - (U i).val * A)) +
      ∑ j, rectHSNorm 1 (R j * A) ^ 2 := by
  unfold matrixCutError
  rw [integral_add
    (integrable_finset_sum _ fun i _ =>
      (matrixSquareSpectralCut_intertwiner_integrable hA hA (U i).val).integrableOn)
    (integrable_finset_sum _ fun j _ =>
      matrixSquareSpectralCut_weighted_integrableOn hA (R j)),
    integral_finset_sum _ fun i _ =>
      (matrixSquareSpectralCut_intertwiner_integrable hA hA (U i).val).integrableOn,
    integral_finset_sum _ fun j _ =>
      matrixSquareSpectralCut_weighted_integrableOn hA (R j)]
  apply add_le_add
  · rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    exact (setIntegral_le_integral (matrixSquareSpectralCut_intertwiner_integrable hA hA (U i).val)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans
      (matrixSquareSpectralCut_unitary_coarea hA (U i))
  · exact le_of_eq (sum_congr rfl fun j _ => matrixSquareSpectralCut_weighted_integral hA (R j))

/-! ## Compression Half-Projection Rounding -/

theorem matrixHalfProjection_compression_le {b y : CMatrix d}
    (hb : IsStarProjection b) (hy : IsStarProjection y) :
    matrixHalfProjection (b * y * b) ≤ b := by
  have hH : (b * y * b).IsHermitian := (matrixProjection_compression_bounds hb hy).1.isSelfAdjoint.isHermitian
  have hmul : (b * y * b) * b = b * y * b := by rw [Matrix.mul_assoc, hb.isIdempotentElem.eq]
  have hle_supp : matrixHalfProjection (b * y * b) ≤ matrixRealSupport (b * y * b) := by
    rw [matrixHalfProjection, matrixRealSupport]
    apply cfc_mono (hf := (b * y * b).finite_real_spectrum.continuousOn _)
      (hg := (b * y * b).finite_real_spectrum.continuousOn _)
    intro x _; unfold spectralStep; by_cases hx : x = 0 <;> split_ifs <;> linarith
  exact hle_supp.trans (matrixRealSupport_le_projection hH hb hmul)

theorem matrixHalfProjection_compression_rank_le {b y : CMatrix d}
    (hb : IsStarProjection b) (hy : IsStarProjection y) :
    (matrixHalfProjection (b * y * b)).rank ≤ y.rank := by
  have hH : (b * y * b).IsHermitian := (matrixProjection_compression_bounds hb hy).1.isSelfAdjoint.isHermitian
  have h1 : (matrixHalfProjection (b * y * b)).rank ≤ (b * y * b).rank :=
    matrix_cfc_rank_le hH (spectralStep (1 / 2)) (by norm_num [spectralStep])
  exact h1.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

theorem matrixHalfProjection_compression_distance_le (r : Nat) {b y : CMatrix d}
    (hb : IsStarProjection b) (hy : IsStarProjection y) :
    rectHSNorm r (y - matrixHalfProjection (b * y * b)) ^ 2 ≤ 2 * matrixTraceReal r ((1 - b) * y) := by
  set A := b * y * b
  set q := matrixHalfProjection A
  have ⟨hA0, hA1⟩ := matrixProjection_compression_bounds hb hy
  have hq : IsStarProjection q := matrixHalfProjection_isStarProjection A
  have hqb : q * b = q := (projection_le_iff_mul_eq_left hq hb).mp (matrixHalfProjection_compression_le hb hy)
  have hbq : b * q = q := (projection_le_iff_mul_eq_right hq hb).mp (matrixHalfProjection_compression_le hb hy)
  have htr_yq : matrixTraceReal r (y * q) = matrixTraceReal r (A * q) := by
    calc matrixTraceReal r (y * q)
        = matrixTraceReal r (y * (b * q * b)) := by rw [hbq, hqb]
      _ = matrixTraceReal r ((b * y * b) * q) := by
          rw [← Matrix.mul_assoc, matrixTraceReal_mul_comm _ _ b]
          simp only [Matrix.mul_assoc]
  have htr_A : matrixTraceReal r A = matrixTraceReal r (b * y) := by
    rw [matrixTraceReal_mul_comm, ← Matrix.mul_assoc, hb.isIdempotentElem.eq]
  have hH : A.IsHermitian := hA0.isSelfAdjoint.isHermitian
  have hsupp_ord : (2 : ℝ) • A + q - (2 : ℝ) • (A * q) ≤ matrixRealSupport A := by
    have hsa : IsSelfAdjoint A := hH
    have hlhs : (2 : ℝ) • A + q - (2 : ℝ) • (A * q) =
        cfc (fun x : ℝ => 2 * x + spectralStep (1 / 2) x - 2 * (x * spectralStep (1 / 2) x)) A := by
      rw [cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
        cfc_add (a := A) _ _ (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
        cfc_const_mul 2 _ A (A.finite_real_spectrum.continuousOn _),
        cfc_const_mul 2 _ A (A.finite_real_spectrum.continuousOn _),
        cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
        cfc_id' ℝ A hsa]
      rfl
    rw [hlhs, matrixRealSupport]
    apply cfc_mono (hf := A.finite_real_spectrum.continuousOn _)
      (hg := A.finite_real_spectrum.continuousOn _)
    intro x _
    by_cases hx : x = 0
    · subst hx; norm_num [spectralStep]
    · rw [if_neg hx]; unfold spectralStep; split_ifs with h <;> linarith
  have htr_supp : matrixTraceReal r (matrixRealSupport A) ≤ matrixTraceReal r y := by
    rw [matrixTraceReal_projection_rank r (matrixRealSupport_isStarProjection A),
      matrixTraceReal_projection_rank r hy]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
    have hr1 : (matrixRealSupport A).rank ≤ A.rank :=
      matrix_cfc_rank_le hH (fun t : ℝ => if t = 0 then (0 : ℝ) else 1) (by simp)
    have hr2 : A.rank ≤ y.rank :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    exact Nat.cast_le.mpr (hr1.trans hr2)
  have htr_ord := (matrixTraceReal_mono r hsupp_ord).trans htr_supp
  simp only [matrixTraceReal_sub, matrixTraceReal_add, matrixTraceReal_real_smul] at htr_ord
  have hdist : rectHSNorm r (y - q) ^ 2 =
      matrixTraceReal r y + matrixTraceReal r q - 2 * matrixTraceReal r (y * q) := by
    rw [rectHSNorm_sub_sq_hermitian r hy.isSelfAdjoint.isHermitian hq.isSelfAdjoint.isHermitian,
      hy.isIdempotentElem.eq, hq.isIdempotentElem.eq]; ring
  have h1mb : matrixTraceReal r ((1 - b) * y) = matrixTraceReal r y - matrixTraceReal r (b * y) := by
    rw [sub_mul, one_mul, matrixTraceReal_sub]
  linarith

theorem matrixHalfProjection_compression_trace_ge (r : Nat) {b y : CMatrix d}
    (hb : IsStarProjection b) (hy : IsStarProjection y) :
    matrixTraceReal r y - 2 * matrixTraceReal r ((1 - b) * y) ≤
      matrixTraceReal r (matrixHalfProjection (b * y * b)) := by
  have hd := matrixHalfProjection_compression_distance_le r hb hy
  set q := matrixHalfProjection (b * y * b)
  have hq : IsStarProjection q := matrixHalfProjection_isStarProjection _
  have hdist : rectHSNorm r (y - q) ^ 2 =
      matrixTraceReal r y + matrixTraceReal r q - 2 * matrixTraceReal r (y * q) := by
    rw [rectHSNorm_sub_sq_hermitian r hy.isSelfAdjoint.isHermitian hq.isSelfAdjoint.isHermitian,
      hy.isIdempotentElem.eq, hq.isIdempotentElem.eq]; ring
  have hyq_le : matrixTraceReal r (y * q) ≤ matrixTraceReal r q := by
    by_cases hd0 : d = 0
    · subst hd0; simp [matrixTraceReal, Matrix.trace]
    · haveI : NeZero d := ⟨hd0⟩
      have h := normalizedTrace_mul_re_mono hq.nonneg hy.le_one
      rw [mul_one, normalizedTrace_mul_comm] at h
      simp only [normalizedTrace_re] at h
      have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
      have htr : (y * q).trace.re ≤ q.trace.re := (div_le_div_iff_of_pos_right hdp).mp h
      exact div_le_div_of_nonneg_right htr (Nat.cast_nonneg r)
  linarith

end SpectralCuts

end MIPStar.Connes.MatrixKit

namespace MIPStar.Connes.AltPort
export MIPStar.Connes.MatrixKit (
  spectralStep spectralStep_nonneg spectralStep_sq spectralStep_sub_sq_eq_indicator
  spectralStep_sq_sub_integrable spectralStep_sq_sub_integral spectralStep_sq_sub_intervalIntegral_le
  exists_le_intervalIntegral_average weighted_abs_sum_sq_le weighted_spectralStep_coarea
  positiveSpectralStep positiveSpectralStep_of_pos positiveSpectralStep_of_nonpos
  positiveSpectralStep_integrable positiveSpectralStep_integral
  positiveSpectralStep_sub_sq_integrable positiveSpectralStep_sub_sq_integral
  spectralStep_square_integrableOn spectralStep_square_integral
  mapStarProjection matrix_cfc_conjugate_gen matrix_cfc_conjugate matrix_cfc_trace matrix_cfc_rank_le
  matrixIntertwinerBasis rectHSNorm_intertwiner_basis rectHSNorm_cfc_intertwiner_sq
  rectHSNorm_intertwiner_spectral_sq rectHSNorm_cfc_intertwiner_le_of_spectral_bound
  rectHSNorm_cfc_abs_sub_le matrix_cfc_intertwine
  matrixHalfProjection matrixHalfProjection_isStarProjection matrixHalfProjection_order_bounds
  matrixSpectralCut matrixSpectralCut_isStarProjection matrixSpectralCut_rank_le
  matrixSpectralCut_le_scaled matrixClosedLowSpectralCut matrixClosedLowSpectralCut_isStarProjection
  matrixClosedLowSpectralCut_mono matrix_spectral_complement_le_closedLow
  matrixClosedLowSpectralCut_complement_le_square matrix_spectral_rounding_posPart_cfc
  real_spectral_rounding_posPart_le_rank_weight matrix_spectral_rounding_posPart_trace_le_projection
  matrixSpectralCut_distance_le matrixEigenbasisTuple matrixEnergyWeight matrixEnergyWeight_nonneg
  matrixEnergyWeight_row_sum matrixEnergyWeight_col_sum matrixCoordinateEnergy_conjugate
  matrixCoordinateEnergy_diagonal normalizedTrace_diagonal_real normalizedTrace_eq_eigenvalue_sum
  matrixCoordinateEnergy_spectral matrixSpectralCut_energy
  matrixSpectralCut_energy_intervalIntegrable exists_matrixSpectralCut_energy_le
  matrixFamilySpectralCut_energy_intervalIntegrable exists_matrixFamilySpectralCut_energy_le
  matrixSquareSpectralCut matrixSquareSpectralCut_isStarProjection
  matrixSquareSpectralCut_intertwiner_integrable matrixSquareSpectralCut_unitary_coarea
  matrixSquareSpectralCut_weighted_eq matrixSquareSpectralCut_weighted_integrableOn
  matrixSquareSpectralCut_weighted_integral matrixSquareSpectralCut_mass_integral
  matrixCutError matrixCutError_nonneg matrixSquareSpectralCut_error_integrableOn
  matrixSquareSpectralCut_error_integral_le
  matrixHalfProjection_compression_le matrixHalfProjection_compression_rank_le
  matrixHalfProjection_compression_distance_le matrixHalfProjection_compression_trace_ge
)
end MIPStar.Connes.AltPort
