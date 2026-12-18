/- MatrixKit: derived from Gao-Yu-Zhi, explicit-linear-system-game-formalization,
   https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization
   commit 714041680d5a7125d0f475d63241e433fce65713.  Rewritten against Mathlib by
   an AI agent with their files in view; many lines coincide with theirs.  Not
   independent work.  See third_party/gao-yu-zhi/README.md. -/
module

public import GaoYuZhi.MatrixKit.Extras

/-!
# MatrixKit.ThresholdPolar — Mathlib-native threshold polar cutoff & coarea

Proof of the threshold polar factor `matrixThresholdPolar X b` and its
coarea energy selection theorem `exists_matrixThresholdPolar_energy_le` via
self-adjoint dilation and signed spectral step integration.
-/

@[expose] public section

namespace MIPStar.Connes.MatrixKit

open MeasureTheory Set
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra
open scoped AltPort.CPCompat

section SignedStep

/-- Odd spectral step `1_{t ≥ b} - 1_{t ≤ -b}` used on self-adjoint dilations. -/
noncomputable def signedSpectralStep (b t : ℝ) : ℝ :=
  spectralStep b t - spectralStep b (-t)

private theorem spectralStep_sq_sub_integral_le' (x y a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ s in a..b, (spectralStep s x - spectralStep s y) ^ 2) ≤ |max x 0 - max y 0| := by
  have hpt : ∀ s ∈ Set.Ioc a b,
      (spectralStep s x - spectralStep s y) ^ 2 =
        Set.indicator (Set.Ioc (min (max x 0) (max y 0)) (max (max x 0) (max y 0)))
          (fun _ => (1 : ℝ)) s := by
    intro s hs
    have hs0 : 0 < s := ha.trans_lt hs.1
    have hns : ¬ (s ≤ 0) := not_le.mpr hs0
    have hx : spectralStep s x = if s ≤ max x 0 then 1 else 0 := by
      simp only [spectralStep, le_max_iff, hns, or_false]
    have hy : spectralStep s y = if s ≤ max y 0 then 1 else 0 := by
      simp only [spectralStep, le_max_iff, hns, or_false]
    rw [hx, hy]
    by_cases h1 : s ≤ max x 0 <;> by_cases h2 : s ≤ max y 0
    · have hmin : s ≤ min (max x 0) (max y 0) := le_min h1 h2
      have hnot : s ∉ Set.Ioc (min (max x 0) (max y 0)) (max (max x 0) (max y 0)) :=
        fun h => not_lt_of_ge hmin h.1
      simp [h1, h2, Set.indicator_of_notMem hnot]
    · have hlt : max y 0 < s := not_le.mp h2
      have hmem : s ∈ Set.Ioc (min (max x 0) (max y 0)) (max (max x 0) (max y 0)) :=
        ⟨(min_le_right _ _).trans_lt hlt, h1.trans (le_max_left _ _)⟩
      simp [h1, h2, Set.indicator_of_mem hmem]
    · have hlt : max x 0 < s := not_le.mp h1
      have hmem : s ∈ Set.Ioc (min (max x 0) (max y 0)) (max (max x 0) (max y 0)) :=
        ⟨(min_le_left _ _).trans_lt hlt, h2.trans (le_max_right _ _)⟩
      simp [h1, h2, Set.indicator_of_mem hmem]
    · have hmax : max (max x 0) (max y 0) < s := max_lt (not_le.mp h1) (not_le.mp h2)
      have hnot : s ∉ Set.Ioc (min (max x 0) (max y 0)) (max (max x 0) (max y 0)) :=
        fun h => not_lt_of_ge h.2 hmax
      simp [h1, h2]
  have hle : ∀ s ∈ Set.Ioc a b,
      (spectralStep s x - spectralStep s y) ^ 2 ≤
        Set.indicator (Set.Ioc (min (max x 0) (max y 0)) (max (max x 0) (max y 0)))
          (fun _ => (1 : ℝ)) s := fun s hs => (hpt s hs).le
  rw [intervalIntegral.integral_of_le hab]
  have hint_ind : Integrable (Set.indicator (Set.Ioc (min (max x 0) (max y 0)) (max (max x 0) (max y 0)))
      (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have hint_lhs : IntegrableOn (fun s => (spectralStep s x - spectralStep s y) ^ 2) (Set.Ioc a b) volume :=
    hint_ind.integrableOn.congr_fun (fun s hs => (hpt s hs).symm) measurableSet_Ioc
  calc ∫ s in Set.Ioc a b, (spectralStep s x - spectralStep s y) ^ 2
      ≤ ∫ s in Set.Ioc a b, Set.indicator (Set.Ioc (min (max x 0) (max y 0)) (max (max x 0) (max y 0)))
          (fun _ => (1 : ℝ)) s := setIntegral_mono_on hint_lhs hint_ind.integrableOn measurableSet_Ioc hle
    _ ≤ ∫ s, Set.indicator (Set.Ioc (min (max x 0) (max y 0)) (max (max x 0) (max y 0)))
          (fun _ => (1 : ℝ)) s := setIntegral_le_integral hint_ind
            (Filter.Eventually.of_forall fun s => Set.indicator_nonneg (fun _ _ => zero_le_one) s)
    _ = (volume (Set.Ioc (min (max x 0) (max y 0)) (max (max x 0) (max y 0)))).toReal := by
          rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
            Measure.real_def]
    _ = max (max x 0) (max y 0) - min (max x 0) (max y 0) := by
          rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max)]
    _ = |max x 0 - max y 0| := by
          rcases le_total (max x 0) (max y 0) with h | h
          · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
          · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

private theorem spectralStep_aemeas (z a b : ℝ) :
    AEStronglyMeasurable (fun s => spectralStep s z) (volume.restrict (Set.uIoc a b)) := by
  have hfn : (fun s => spectralStep s z) = Set.indicator (Set.Iic z) (fun _ => (1 : ℝ)) := by
    ext s; simp [spectralStep, Set.indicator, Set.mem_Iic]
  rw [hfn, Set.uIoc]
  exact ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Iic).aestronglyMeasurable

private theorem spectralStep_sq_sub_intervalIntegrable' (x y a b : ℝ) :
    IntervalIntegrable (fun s => (spectralStep s x - spectralStep s y) ^ 2) volume a b := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (C := (4 : ℝ)) (hs := by rw [Set.uIoc]; exact measure_Ioc_lt_top.ne)).mono'
    (((spectralStep_aemeas x a b).sub (spectralStep_aemeas y a b)).pow 2)
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  have hb : ∀ z, |spectralStep s z| ≤ 1 := fun z => by unfold spectralStep; split_ifs <;> norm_num
  have h3 := abs_sub (spectralStep s x) (spectralStep s y)
  nlinarith [abs_nonneg (spectralStep s x - spectralStep s y), hb x, hb y]

private theorem signedSpectralStep_sq_sub_intervalIntegrable' (x y a b : ℝ) :
    IntervalIntegrable (fun s => (signedSpectralStep s x - signedSpectralStep s y) ^ 2) volume a b := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (C := (16 : ℝ)) (hs := by rw [Set.uIoc]; exact measure_Ioc_lt_top.ne)).mono'
    ((((spectralStep_aemeas x a b).sub (spectralStep_aemeas (-x) a b)).sub
      ((spectralStep_aemeas y a b).sub (spectralStep_aemeas (-y) a b))).pow 2)
    (Filter.Eventually.of_forall fun s => ?_)
  have hb : ∀ z, |spectralStep s z| ≤ 1 := fun z => by unfold spectralStep; split_ifs <;> norm_num
  have hdiff : |signedSpectralStep s x - signedSpectralStep s y| ≤ 4 := by
    unfold signedSpectralStep
    have h1 := abs_sub (spectralStep s x) (spectralStep s (-x))
    have h2 := abs_sub (spectralStep s y) (spectralStep s (-y))
    have h3 := abs_sub (spectralStep s x - spectralStep s (-x)) (spectralStep s y - spectralStep s (-y))
    linarith [hb x, hb (-x), hb y, hb (-y)]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  nlinarith [abs_nonneg (signedSpectralStep s x - signedSpectralStep s y)]

private theorem signedSpectralStep_sq_sub_integral_le (x y a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ s in a..b, (signedSpectralStep s x - signedSpectralStep s y) ^ 2) ≤ 2 * |x - y| := by
  have hpt : ∀ s, (signedSpectralStep s x - signedSpectralStep s y) ^ 2 ≤
      2 * (spectralStep s x - spectralStep s y) ^ 2 +
      2 * (spectralStep s (-x) - spectralStep s (-y)) ^ 2 := fun s => by
    unfold signedSpectralStep
    nlinarith [sq_nonneg ((spectralStep s x - spectralStep s y) + (spectralStep s (-x) - spectralStep s (-y)))]
  have hi_pos := spectralStep_sq_sub_intervalIntegrable' x y a b
  have hi_neg := spectralStep_sq_sub_intervalIntegrable' (-x) (-y) a b
  have hmono := intervalIntegral.integral_mono_on hab
    (signedSpectralStep_sq_sub_intervalIntegrable' x y a b)
    ((hi_pos.const_mul 2).add (hi_neg.const_mul 2)) (fun s _ => hpt s)
  rw [intervalIntegral.integral_add (hi_pos.const_mul 2) (hi_neg.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have h1 := spectralStep_sq_sub_integral_le' x y a b ha hab
  have h2 := spectralStep_sq_sub_integral_le' (-x) (-y) a b ha hab
  have habs : |max x 0 - max y 0| + |max (-x) 0 - max (-y) 0| = |x - y| := by
    rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
    · simp only [max_eq_right hx, max_eq_right hy, sub_self, abs_zero, zero_add,
        max_eq_left (neg_nonneg.mpr hx), max_eq_left (neg_nonneg.mpr hy)]
      rw [show -x - -y = -(x - y) by ring, abs_neg]
    · simp only [max_eq_right hx, max_eq_left hy, max_eq_left (neg_nonneg.mpr hx),
        max_eq_right (neg_nonpos.mpr hy), zero_sub, sub_zero, abs_neg,
        abs_of_nonneg hy, abs_of_nonneg (neg_nonneg.mpr hx), abs_of_nonpos (by linarith : x - y ≤ 0)]
      ring
    · simp only [max_eq_left hx, max_eq_right hy, max_eq_right (neg_nonpos.mpr hx),
        max_eq_left (neg_nonneg.mpr hy), sub_zero, zero_sub, abs_neg,
        abs_of_nonneg hx, abs_of_nonneg (neg_nonneg.mpr hy), abs_of_nonneg (by linarith : 0 ≤ x - y)]
      ring
    · simp only [max_eq_left hx, max_eq_left hy, max_eq_right (neg_nonpos.mpr hx),
        max_eq_right (neg_nonpos.mpr hy), sub_self, abs_zero, add_zero]
  linarith

end SignedStep

section ThresholdPolar

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
noncomputable def matrixUpperSpectralProjection (A : Matrix κ κ ℂ) (b : ℝ) : Matrix κ κ ℂ :=
  cfc (spectralStep b) A

omit [Fintype ι] [DecidableEq ι] in
theorem matrixUpperSpectralProjection_projection (A : Matrix κ κ ℂ) (b : ℝ) :
    IsStarProjection (matrixUpperSpectralProjection A b) := by
  refine ⟨?_, IsSelfAdjoint.cfc⟩
  show matrixUpperSpectralProjection A b * matrixUpperSpectralProjection A b =
    matrixUpperSpectralProjection A b
  rw [matrixUpperSpectralProjection, ← cfc_mul (a := A) (spectralStep b) (spectralStep b)
    (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun t _ => by unfold spectralStep; split_ifs <;> norm_num

omit [Fintype ι] [DecidableEq ι] in
theorem matrixRealSupport_mul_upperSpectralProjection (A : Matrix κ κ ℂ) {b : ℝ} (hb : 0 < b) :
    matrixRealSupport A * matrixUpperSpectralProjection A b =
      matrixUpperSpectralProjection A b := by
  rw [matrixRealSupport, matrixUpperSpectralProjection,
    ← cfc_mul (a := A) _ _ (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _)]
  exact cfc_congr fun t _ => by
    unfold spectralStep
    by_cases ht : b ≤ t
    · have hne : t ≠ 0 := (hb.trans_le ht).ne'
      simp [ht, hne]
    · simp [ht]

omit [DecidableEq ι] in
noncomputable def matrixThresholdPolar (X : Matrix ι κ ℂ) (b : ℝ) : Matrix ι κ ℂ :=
  matrixRectPolar X * matrixUpperSpectralProjection (matrixRectAbs X) b

omit [DecidableEq ι] in
theorem matrixThresholdPolar_initial (X : Matrix ι κ ℂ) {b : ℝ} (hb : 0 < b) :
    (matrixThresholdPolar X b)ᴴ * matrixThresholdPolar X b =
      matrixUpperSpectralProjection (matrixRectAbs X) b := by
  classical
  have hQ := matrixUpperSpectralProjection_projection (matrixRectAbs X) b
  rw [matrixThresholdPolar, Matrix.conjTranspose_mul, hQ.isSelfAdjoint.isHermitian.eq]
  calc matrixUpperSpectralProjection (matrixRectAbs X) b * (matrixRectPolar X)ᴴ *
        (matrixRectPolar X * matrixUpperSpectralProjection (matrixRectAbs X) b)
      = matrixUpperSpectralProjection (matrixRectAbs X) b *
        ((matrixRectPolar X)ᴴ * matrixRectPolar X) * matrixUpperSpectralProjection (matrixRectAbs X) b := by
          simp only [Matrix.mul_assoc]
    _ = matrixUpperSpectralProjection (matrixRectAbs X) b := by
          rw [matrixRectPolar_initial, Matrix.mul_assoc,
            matrixRealSupport_mul_upperSpectralProjection _ hb, hQ.isIdempotentElem.eq]

omit [DecidableEq ι] in
theorem matrixThresholdPolar_partialIsometry (X : Matrix ι κ ℂ) {b : ℝ} (hb : 0 < b) :
    IsStarProjection ((matrixThresholdPolar X b)ᴴ * matrixThresholdPolar X b) := by
  rw [matrixThresholdPolar_initial X hb]
  exact matrixUpperSpectralProjection_projection _ _

private theorem matrix_cfc_sqrt_real {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : 0 ≤ M) : CFC.sqrt M = cfc Real.sqrt M := by
  refine (CFC.sqrt_eq_iff M (cfc Real.sqrt M) hM (cfc_nonneg fun _ _ => Real.sqrt_nonneg _)).mpr ?_
  rw [← cfc_mul (a := M) Real.sqrt Real.sqrt Real.continuous_sqrt.continuousOn Real.continuous_sqrt.continuousOn]
  exact (cfc_congr fun t ht => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hM ht)).trans
    (cfc_id' ℝ M hM.isSelfAdjoint)

private theorem matrixRectAbs_polar_intertwine' (X : Matrix ι κ ℂ) :
    matrixRectAbs Xᴴ * matrixRectPolar X = matrixRectPolar X * matrixRectAbs X := by
  have hG : (Xᴴᴴ * Xᴴ) * matrixRectPolar X = matrixRectPolar X * (Xᴴ * X) := by
    rw [Matrix.conjTranspose_conjTranspose, matrixRectPolar, Matrix.mul_assoc X,
      ← Matrix.mul_assoc Xᴴ X, ← matrixRectAbs_mul_self,
      Matrix.mul_assoc (matrixRectAbs X) (matrixRectAbs X) (matrixRealInv _),
      mul_matrixRealInv (matrixRectAbs_isHermitian X),
      mul_matrixRealSupport (matrixRectAbs_isHermitian X)]
    calc X * matrixRectAbs X
        = X * (matrixRealSupport (matrixRectAbs X) * matrixRectAbs X) := by
            rw [matrixRealSupport_mul (matrixRectAbs_isHermitian X)]
      _ = X * ((matrixRealInv (matrixRectAbs X) * matrixRectAbs X) * matrixRectAbs X) := by
            rw [matrixRealInv_mul (matrixRectAbs_isHermitian X)]
      _ = (X * matrixRealInv (matrixRectAbs X)) * (matrixRectAbs X * matrixRectAbs X) := by
            rw [Matrix.mul_assoc (matrixRealInv _), ← Matrix.mul_assoc]
  have h1 := matrix_cfc_intertwine (Matrix.posSemidef_conjTranspose_mul_self Xᴴ).isHermitian
    (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian Real.sqrt (matrixRectPolar X) hG
  rw [matrixRectAbs, matrixRectAbs,
    matrix_cfc_sqrt_real (Matrix.posSemidef_conjTranspose_mul_self Xᴴ).nonneg,
    matrix_cfc_sqrt_real (Matrix.posSemidef_conjTranspose_mul_self X).nonneg]
  exact h1

private theorem matrixThresholdPolar_conjTranspose' (X : Matrix ι κ ℂ) (b : ℝ) :
    (matrixThresholdPolar X b)ᴴ = matrixThresholdPolar Xᴴ b := by
  have he := matrix_cfc_intertwine (matrixRectAbs_isHermitian Xᴴ) (matrixRectAbs_isHermitian X)
    (spectralStep b) (matrixRectPolar X) (matrixRectAbs_polar_intertwine' X)
  have hc := congrArg Matrix.conjTranspose he
  have h1 : (cfc (spectralStep b) (matrixRectAbs Xᴴ)).IsHermitian := IsSelfAdjoint.cfc.isHermitian
  have h2 : (cfc (spectralStep b) (matrixRectAbs X)).IsHermitian := IsSelfAdjoint.cfc.isHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h1.eq, h2.eq] at hc
  simpa only [matrixThresholdPolar, matrixUpperSpectralProjection, Matrix.conjTranspose_mul, h2.eq,
    ← matrixRectPolar_conjTranspose] using hc.symm

private theorem cfc_mulVec_of_eigenvector {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) {c : ℝ} {z : α → ℂ}
    (hz : M.mulVec z = (c : ℂ) • z) : (cfc f M).mulVec z = (f c : ℂ) • z := by
  have hconj := matrix_cfc_conjugate_gen hM f
  set U := hM.eigenvectorUnitary.val
  have hMspec : M = U * Matrix.diagonal (fun p => (hM.eigenvalues p : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  have hU1 : Uᴴ * U = 1 := by simpa [U, Matrix.star_eq_conjTranspose] using hM.eigenvectorUnitary.prop.1
  have hU2 : U * Uᴴ = 1 := by simpa [U, Matrix.star_eq_conjTranspose] using hM.eigenvectorUnitary.prop.2
  have hcoord : ∀ p, hM.eigenvalues p ≠ c → (Uᴴ.mulVec z) p = 0 := by
    intro p hne
    have h1 : (Matrix.diagonal (fun q => (hM.eigenvalues q : ℂ))).mulVec (Uᴴ.mulVec z) =
        (c : ℂ) • (Uᴴ.mulVec z) := by
      have := congrArg Uᴴ.mulVec hz
      rw [Matrix.mulVec_smul, hMspec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc Uᴴ (U * _), ← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul,
        ← Matrix.mulVec_mulVec] at this
      exact this
    have hp := congrFun h1 p
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hp
    have hsub : ((hM.eigenvalues p : ℂ) - (c : ℂ)) * (Uᴴ.mulVec z) p = 0 := by linear_combination hp
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))
  rw [hconj, Matrix.star_eq_conjTranspose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hdiag : (Matrix.diagonal (fun p => (f (hM.eigenvalues p) : ℂ))).mulVec (Uᴴ.mulVec z) =
      (f c : ℂ) • (Uᴴ.mulVec z) := by
    ext p
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hpc : hM.eigenvalues p = c
    · rw [hpc]
    · rw [hcoord p hpc, mul_zero, mul_zero]
  rw [hdiag, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]

private theorem matrixSelfAdjointDilation_thresholdPolar_pos (X : Matrix ι κ ℂ) {b : ℝ} (hb : 0 < b) :
    matrixSelfAdjointDilation (matrixThresholdPolar X b) =
      cfc (signedSpectralStep b) (matrixSelfAdjointDilation X) := by
  set D := matrixSelfAdjointDilation X
  set P := matrixSelfAdjointDilation (matrixThresholdPolar X b)
  have hD : D.IsHermitian := matrixSelfAdjointDilation_isHermitian X
  have hQ_cfc : cfc (signedSpectralStep b) D = hD.eigenvectorUnitary.val *
      Matrix.diagonal (fun k => ((signedSpectralStep b (hD.eigenvalues k) : ℝ) : ℂ)) *
      star hD.eigenvectorUnitary.val :=
    matrix_cfc_conjugate_gen hD (signedSpectralStep b)
  have hsign_val : ∀ (t : ℝ), (t : ℂ) * (((if |t| = 0 then (0 : ℝ) else |t|⁻¹) : ℝ) : ℂ) *
      (spectralStep b |t| : ℂ) = (signedSpectralStep b t : ℂ) := by
    intro t
    by_cases ht0 : t = 0
    · subst ht0; simp [signedSpectralStep, spectralStep, not_le.mpr hb]
    · have habs : |t| ≠ 0 := abs_ne_zero.mpr ht0
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · have h1 : spectralStep b t = 0 := if_neg (not_le.mpr (hneg.trans hb))
        have h2 : |t| = -t := abs_of_neg hneg
        rw [if_neg habs, h2, signedSpectralStep, h1, zero_sub]
        have hmul : (t : ℂ) * ((-t)⁻¹ : ℝ) = -1 := by
          rw [← Complex.ofReal_mul, inv_neg, mul_neg, mul_inv_cancel₀ ht0]; norm_num
        rw [hmul, neg_one_mul, Complex.ofReal_neg]
      · have h1 : spectralStep b (-t) = 0 := if_neg (not_le.mpr ((neg_lt_zero.mpr hpos).trans hb))
        have h2 : |t| = t := abs_of_pos hpos
        rw [if_neg habs, h2, signedSpectralStep, h1, sub_zero]
        have hmul : (t : ℂ) * (t⁻¹ : ℝ) = 1 := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ ht0]; norm_num
        rw [hmul, one_mul]
  have hPeig : ∀ k : ι ⊕ κ, P.mulVec (hD.eigenvectorBasis k).ofLp =
      ((signedSpectralStep b (hD.eigenvalues k) : ℝ) : ℂ) • (hD.eigenvectorBasis k).ofLp := by
    intro k
    set lam := hD.eigenvalues k
    let v : ι ⊕ κ → ℂ := (hD.eigenvectorBasis k).ofLp
    let u : ι → ℂ := fun i => v (Sum.inl i)
    let w : κ → ℂ := fun j => v (Sum.inr j)
    have hv : D.mulVec v = (lam : ℂ) • v := hD.mulVec_eigenvectorBasis k
    have hXw : X.mulVec w = (lam : ℂ) • u := by
      ext i
      have hi := congrFun hv (Sum.inl i)
      simpa [D, matrixSelfAdjointDilation, Matrix.fromBlocks_mulVec, u, w] using hi
    have hXhu : Xᴴ.mulVec u = (lam : ℂ) • w := by
      ext j
      have hj := congrFun hv (Sum.inr j)
      simpa [D, matrixSelfAdjointDilation, Matrix.fromBlocks_mulVec, u, w] using hj
    have hG_w : (Xᴴ * X).mulVec w = ((lam ^ 2 : ℝ) : ℂ) • w := by
      rw [← Matrix.mulVec_mulVec, hXw, Matrix.mulVec_smul, hXhu, smul_smul, sq, Complex.ofReal_mul]
    have hG_u : (Xᴴᴴ * Xᴴ).mulVec u = ((lam ^ 2 : ℝ) : ℂ) • u := by
      rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec, hXhu, Matrix.mulVec_smul,
        hXw, smul_smul, sq, Complex.ofReal_mul]
    have hAw : (matrixRectAbs X).mulVec w = ((|lam| : ℝ) : ℂ) • w := by
      rw [matrixRectAbs, matrix_cfc_sqrt_real (Matrix.posSemidef_conjTranspose_mul_self X).nonneg]
      simpa only [Real.sqrt_sq_eq_abs] using
        cfc_mulVec_of_eigenvector (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian Real.sqrt hG_w
    have hAu : (matrixRectAbs Xᴴ).mulVec u = ((|lam| : ℝ) : ℂ) • u := by
      rw [matrixRectAbs, matrix_cfc_sqrt_real (Matrix.posSemidef_conjTranspose_mul_self Xᴴ).nonneg]
      simpa only [Real.sqrt_sq_eq_abs] using
        cfc_mulVec_of_eigenvector (Matrix.posSemidef_conjTranspose_mul_self Xᴴ).isHermitian Real.sqrt hG_u
    have hinv_w := cfc_mulVec_of_eigenvector (matrixRectAbs_isHermitian X)
      (fun t : ℝ => if t = 0 then (0 : ℝ) else t⁻¹) hAw
    have hinv_u := cfc_mulVec_of_eigenvector (matrixRectAbs_isHermitian Xᴴ)
      (fun t : ℝ => if t = 0 then (0 : ℝ) else t⁻¹) hAu
    have hup_w := cfc_mulVec_of_eigenvector (matrixRectAbs_isHermitian X) (spectralStep b) hAw
    have hup_u := cfc_mulVec_of_eigenvector (matrixRectAbs_isHermitian Xᴴ) (spectralStep b) hAu
    have hP_top : (matrixThresholdPolar X b).mulVec w = ((signedSpectralStep b lam : ℝ) : ℂ) • u := by
      rw [matrixThresholdPolar, matrixRectPolar, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, show matrixUpperSpectralProjection (matrixRectAbs X) b =
          cfc (spectralStep b) (matrixRectAbs X) from rfl, hup_w, Matrix.mulVec_smul,
        show matrixRealInv (matrixRectAbs X) = cfc (fun t : ℝ => if t = 0 then (0 : ℝ) else t⁻¹) (matrixRectAbs X) from rfl,
        hinv_w, Matrix.mulVec_smul, Matrix.mulVec_smul, hXw, smul_smul, smul_smul]
      congr 1
      have := hsign_val lam
      ring_nf at this ⊢
      exact this
    have hP_bot : (matrixThresholdPolar X b)ᴴ.mulVec u = ((signedSpectralStep b lam : ℝ) : ℂ) • w := by
      rw [matrixThresholdPolar_conjTranspose', matrixThresholdPolar, matrixRectPolar, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        show matrixUpperSpectralProjection (matrixRectAbs Xᴴ) b =
          cfc (spectralStep b) (matrixRectAbs Xᴴ) from rfl, hup_u, Matrix.mulVec_smul,
        show matrixRealInv (matrixRectAbs Xᴴ) = cfc (fun t : ℝ => if t = 0 then (0 : ℝ) else t⁻¹) (matrixRectAbs Xᴴ) from rfl,
        hinv_u, Matrix.mulVec_smul, Matrix.mulVec_smul, hXhu, smul_smul, smul_smul]
      congr 1
      have := hsign_val lam
      ring_nf at this ⊢
      exact this
    ext x
    cases x with
    | inl i => simpa [P, matrixSelfAdjointDilation, Matrix.fromBlocks_mulVec, u, w] using congrFun hP_top i
    | inr j => simpa [P, matrixSelfAdjointDilation, Matrix.fromBlocks_mulVec, u, w] using congrFun hP_bot j
  set U := hD.eigenvectorUnitary.val
  have hPU : P * U = U * Matrix.diagonal (fun k => ((signedSpectralStep b (hD.eigenvalues k) : ℝ) : ℂ)) := by
    ext x k
    have hcol : (P * U) x k = (P.mulVec (hD.eigenvectorBasis k).ofLp) x := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, U, Matrix.IsHermitian.eigenvectorUnitary_apply]
    rw [hcol, hPeig k, Pi.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
    simp [U, Matrix.IsHermitian.eigenvectorUnitary_apply, mul_comm]
  have hU2 : U * star U = 1 := hD.eigenvectorUnitary.prop.2
  rw [hQ_cfc, ← hPU, Matrix.mul_assoc, hU2, Matrix.mul_one]

private theorem matrixSelfAdjointDilation_unitary_conj
    (V : Matrix.unitaryGroup ι ℂ) (U : Matrix.unitaryGroup κ ℂ) (X : Matrix ι κ ℂ) :
    Matrix.fromBlocks V.val 0 0 U.val * matrixSelfAdjointDilation X *
      (Matrix.fromBlocks V.val 0 0 U.val)ᴴ =
    matrixSelfAdjointDilation (V.val * X * U.valᴴ) := by
  simp only [matrixSelfAdjointDilation, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private theorem fromBlocks_unitary (V : Matrix.unitaryGroup ι ℂ) (U : Matrix.unitaryGroup κ ℂ) :
    Matrix.fromBlocks V.val 0 0 U.val ∈ Matrix.unitaryGroup (ι ⊕ κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply]
  have hV : V.valᴴ * V.val = 1 := by simpa [Matrix.star_eq_conjTranspose] using V.prop.1
  have hU : U.valᴴ * U.val = 1 := by simpa [Matrix.star_eq_conjTranspose] using U.prop.1
  simp [hV, hU, Matrix.fromBlocks_one]

private theorem rectHSNorm_signedSpectral_sub_weighted {α : Type*} [Fintype α] [DecidableEq α]
    (r : ℕ) {H K : Matrix α α ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian) (f : ℝ → ℝ) :
    rectHSNorm r (cfc f H - cfc f K) ^ 2 =
      if r = 0 then 0 else
        (∑ i : α, ∑ j : α,
          ‖(hH.eigenvectorUnitary.valᴴ * hK.eigenvectorUnitary.val) i j‖ ^ 2 *
            (f (hH.eigenvalues i) - f (hK.eigenvalues j)) ^ 2) / (r : ℝ) := by
  set U := hH.eigenvectorUnitary
  set V := hK.eigenvectorUnitary
  set W : Matrix α α ℂ := U.valᴴ * V.val
  have hdiff : U.valᴴ * (cfc f H - cfc f K) * V.val =
      Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * W -
      W * Matrix.diagonal (fun j => (f (hK.eigenvalues j) : ℂ)) := by
    rw [matrix_cfc_conjugate_gen hH f, matrix_cfc_conjugate_gen hK f,
      Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose]
    have hU : U.valᴴ * U.val = 1 := by simpa [Matrix.star_eq_conjTranspose] using U.prop.1
    have hV : V.valᴴ * V.val = 1 := by simpa [Matrix.star_eq_conjTranspose] using V.prop.1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have h1 : U.valᴴ * (U.val * (Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * (U.valᴴ * V.val))) =
        Matrix.diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * W := by
      rw [← Matrix.mul_assoc U.valᴴ U.val, hU, Matrix.one_mul]
    have h2 : U.valᴴ * (V.val * (Matrix.diagonal (fun i => (f (hK.eigenvalues i) : ℂ)) * (V.valᴴ * V.val))) =
        W * Matrix.diagonal (fun i => (f (hK.eigenvalues i) : ℂ)) := by
      rw [hV, Matrix.mul_one, ← Matrix.mul_assoc U.valᴴ V.val]
    rw [h1, h2]
  have hnorm : rectHSNorm r (cfc f H - cfc f K) =
      rectHSNorm r (U.valᴴ * (cfc f H - cfc f K) * V.val) := by
    have h1 := rectHSNorm_mul_unitary r (U.valᴴ * (cfc f H - cfc f K)) V
    have h2 := rectHSNorm_unitary_mul r (U⁻¹) (cfc f H - cfc f K)
    change rectHSNorm r (cfc f H - cfc f K) = _
    rw [h1]
    simpa [Matrix.star_eq_conjTranspose] using h2.symm
  rw [hnorm, hdiff]
  split_ifs with hr
  · subst hr; simp [rectHSNorm]
  · rw [rectHSNorm_sq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hfac : (f (hH.eigenvalues i) : ℂ) * W i j - W i j * (f (hK.eigenvalues j) : ℂ) =
        W i j * ((f (hH.eigenvalues i) - f (hK.eigenvalues j) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hfac, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem rectHSNorm_signedSpectral_sub_coarea' {α : Type*} [Fintype α] [DecidableEq α]
    (r : ℕ) (hdim : Fintype.card α ≤ 4 * r) {H K : Matrix α α ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun s => rectHSNorm r (cfc (signedSpectralStep s) H - cfc (signedSpectralStep s) K) ^ 2) volume a b ∧
    (∫ s in a..b, rectHSNorm r (cfc (signedSpectralStep s) H - cfc (signedSpectralStep s) K) ^ 2) ≤
      4 * rectHSNorm r (H - K) := by
  set W : Matrix α α ℂ := hH.eigenvectorUnitary.valᴴ * hK.eigenvectorUnitary.val
  have hrew : ∀ s, rectHSNorm r (cfc (signedSpectralStep s) H - cfc (signedSpectralStep s) K) ^ 2 =
      if r = 0 then 0 else
        (∑ i : α, ∑ j : α, ‖W i j‖ ^ 2 *
          (signedSpectralStep s (hH.eigenvalues i) - signedSpectralStep s (hK.eigenvalues j)) ^ 2) / (r : ℝ) :=
    fun s => rectHSNorm_signedSpectral_sub_weighted r hH hK (signedSpectralStep s)
  by_cases hr : r = 0
  · subst hr
    simp only [hrew, ↓reduceIte]
    exact ⟨intervalIntegrable_const, by simp [rectHSNorm]⟩
  · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    have hterm_int : ∀ i j : α, IntervalIntegrable
        (fun s => ‖W i j‖ ^ 2 * (signedSpectralStep s (hH.eigenvalues i) -
          signedSpectralStep s (hK.eigenvalues j)) ^ 2) volume a b := fun i j =>
      (signedSpectralStep_sq_sub_intervalIntegrable' _ _ a b).const_mul _
    have hi1 : ∀ i : α, IntervalIntegrable (fun s => ∑ j : α, ‖W i j‖ ^ 2 *
        (signedSpectralStep s (hH.eigenvalues i) - signedSpectralStep s (hK.eigenvalues j)) ^ 2) volume a b := fun i => by
      convert IntervalIntegrable.sum (s := Finset.univ)
        (f := fun j s => ‖W i j‖ ^ 2 * (signedSpectralStep s (hH.eigenvalues i) -
          signedSpectralStep s (hK.eigenvalues j)) ^ 2) (fun j _ => hterm_int i j) using 1
      ext s; simp
    have hsum_int : IntervalIntegrable (fun s => (∑ i : α, ∑ j : α, ‖W i j‖ ^ 2 *
        (signedSpectralStep s (hH.eigenvalues i) - signedSpectralStep s (hK.eigenvalues j)) ^ 2) / (r : ℝ)) volume a b := by
      refine IntervalIntegrable.div_const ?_ _
      convert IntervalIntegrable.sum (s := Finset.univ)
        (f := fun i s => ∑ j : α, ‖W i j‖ ^ 2 * (signedSpectralStep s (hH.eigenvalues i) -
          signedSpectralStep s (hK.eigenvalues j)) ^ 2) (fun i _ => hi1 i) using 1
      ext s; simp
    refine ⟨by simpa only [hrew, hr, ↓reduceIte] using hsum_int, ?_⟩
    simp only [hrew, hr, ↓reduceIte]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_finset_sum (fun i _ => hi1 i)]
    have hbound1 : (∑ i : α, ∫ s in a..b, ∑ j : α, ‖W i j‖ ^ 2 *
        (signedSpectralStep s (hH.eigenvalues i) - signedSpectralStep s (hK.eigenvalues j)) ^ 2) ≤
        2 * ∑ i : α, ∑ j : α, ‖W i j‖ ^ 2 * |hH.eigenvalues i - hK.eigenvalues j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [intervalIntegral.integral_finset_sum (fun j _ => hterm_int i j), Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [intervalIntegral.integral_const_mul]
      have h1 := signedSpectralStep_sq_sub_integral_le (hH.eigenvalues i) (hK.eigenvalues j) a b ha hab
      nlinarith [sq_nonneg ‖W i j‖]
    have hW_mass : ∑ i : α, ∑ j : α, ‖W i j‖ ^ 2 = (Fintype.card α : ℝ) := by
      have hW_unit : Wᴴ * W = 1 := by
        have hU : hH.eigenvectorUnitary.val * hH.eigenvectorUnitary.valᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using hH.eigenvectorUnitary.prop.2
        have hV : hK.eigenvectorUnitary.valᴴ * hK.eigenvectorUnitary.val = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using hK.eigenvectorUnitary.prop.1
        calc Wᴴ * W = hK.eigenvectorUnitary.valᴴ * (hH.eigenvectorUnitary.val *
              hH.eigenvectorUnitary.valᴴ) * hK.eigenvectorUnitary.val := by
                simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = 1 := by rw [hU, Matrix.mul_one, hV]
      have htr : (Matrix.trace (Wᴴ * W)).re = (Fintype.card α : ℝ) := by
        rw [hW_unit, Matrix.trace_one, Complex.natCast_re]
      rw [← htr]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [Finset.sum_comm]
    have hHK_sq : rectHSNorm r (H - K) ^ 2 =
        (∑ i : α, ∑ j : α, ‖W i j‖ ^ 2 * (hH.eigenvalues i - hK.eigenvalues j) ^ 2) / (r : ℝ) := by
      have h1 := rectHSNorm_signedSpectral_sub_weighted r hH hK (fun t : ℝ => t)
      rw [cfc_id' ℝ H hH.isSelfAdjoint, cfc_id' ℝ K hK.isSelfAdjoint] at h1
      simpa only [hr, ↓reduceIte] using h1
    have hcs : (∑ i : α, ∑ j : α, ‖W i j‖ ^ 2 * |hH.eigenvalues i - hK.eigenvalues j|) ^ 2 ≤
        (Fintype.card α : ℝ) * (∑ i : α, ∑ j : α, ‖W i j‖ ^ 2 * (hH.eigenvalues i - hK.eigenvalues j) ^ 2) := by
      rw [← hW_mass]
      have hprod := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (α × α)))
        (f := fun p : α × α => ‖W p.1 p.2‖)
        (g := fun p : α × α => ‖W p.1 p.2‖ * |hH.eigenvalues p.1 - hK.eigenvalues p.2|)
      have hL : ∑ p : α × α, ‖W p.1 p.2‖ * (‖W p.1 p.2‖ * |hH.eigenvalues p.1 - hK.eigenvalues p.2|) =
          ∑ i : α, ∑ j : α, ‖W i j‖ ^ 2 * |hH.eigenvalues i - hK.eigenvalues j| := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hR1 : ∑ p : α × α, ‖W p.1 p.2‖ ^ 2 = ∑ i : α, ∑ j : α, ‖W i j‖ ^ 2 :=
        Fintype.sum_prod_type _
      have hR2 : ∑ p : α × α, (‖W p.1 p.2‖ * |hH.eigenvalues p.1 - hK.eigenvalues p.2|) ^ 2 =
          ∑ i : α, ∑ j : α, ‖W i j‖ ^ 2 * (hH.eigenvalues i - hK.eigenvalues j) ^ 2 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [mul_pow, sq_abs]
      rwa [hL, hR1, hR2] at hprod
    have hcs_sqrt : (∑ i : α, ∑ j : α, ‖W i j‖ ^ 2 * |hH.eigenvalues i - hK.eigenvalues j|) / (r : ℝ) ≤
        2 * rectHSNorm r (H - K) := by
      have hcard_r : (Fintype.card α : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast hdim
      have hsum_nonneg : 0 ≤ ∑ i : α, ∑ j : α, ‖W i j‖ ^ 2 * |hH.eigenvalues i - hK.eigenvalues j| :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)
      apply (sq_le_sq₀ (div_nonneg hsum_nonneg hr_pos.le) (mul_nonneg (by norm_num) (rectHSNorm_nonneg r _))).mp
      rw [div_pow, mul_pow, hHK_sq, show (2 : ℝ) ^ 2 = 4 by norm_num]
      rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
      have hmul : 4 * ((∑ i : α, ∑ j : α, ‖W i j‖ ^ 2 * (hH.eigenvalues i - hK.eigenvalues j) ^ 2) / (r : ℝ)) * (r : ℝ) ^ 2 =
          (4 * (r : ℝ)) * (∑ i : α, ∑ j : α, ‖W i j‖ ^ 2 * (hH.eigenvalues i - hK.eigenvalues j) ^ 2) := by
        field_simp
      rw [hmul]
      exact hcs.trans (mul_le_mul_of_nonneg_right hcard_r
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    calc (∑ i : α, ∫ s in a..b, ∑ j : α, ‖W i j‖ ^ 2 *
            (signedSpectralStep s (hH.eigenvalues i) - signedSpectralStep s (hK.eigenvalues j)) ^ 2) / (r : ℝ)
        ≤ (2 * ∑ i : α, ∑ j : α, ‖W i j‖ ^ 2 * |hH.eigenvalues i - hK.eigenvalues j|) / (r : ℝ) :=
          div_le_div_of_nonneg_right hbound1 hr_pos.le
      _ = 2 * ((∑ i : α, ∑ j : α, ‖W i j‖ ^ 2 * |hH.eigenvalues i - hK.eigenvalues j|) / (r : ℝ)) := by ring
      _ ≤ 2 * (2 * rectHSNorm r (H - K)) := by linarith
      _ = 4 * rectHSNorm r (H - K) := by ring

theorem exists_matrixThresholdPolar_energy_le {h : ℕ} [NeZero h] (r : ℕ)
    (hdim : Fintype.card ι + Fintype.card κ ≤ 4 * r)
    (U : Fin h → Matrix.unitaryGroup κ ℂ) (V : Fin h → Matrix.unitaryGroup ι ℂ)
    (X : Matrix ι κ ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ b ∈ Icc a (2 * a), matrixIntertwiningEnergy r U V (matrixThresholdPolar X b) ≤
      2 * Real.sqrt (matrixIntertwiningEnergy r U V X) / a := by
  have hab : a < 2 * a := by linarith
  have hdim_sum : Fintype.card (ι ⊕ κ) ≤ 4 * r := by simpa [Fintype.card_sum] using hdim
  -- Relate each coordinate commutator to the dilated Hermitian signed-step commutator for s > 0
  have hcoord : ∀ j : Fin h,
      IntervalIntegrable (fun s => rectHSNorm r ((V j).val * matrixThresholdPolar X s -
        matrixThresholdPolar X s * (U j).val) ^ 2) volume a (2 * a) ∧
      (∫ s in a..(2 * a), rectHSNorm r ((V j).val * matrixThresholdPolar X s -
        matrixThresholdPolar X s * (U j).val) ^ 2) ≤
      4 * rectHSNorm r ((V j).val * X - X * (U j).val) := by
    intro j
    let W : Matrix.unitaryGroup (ι ⊕ κ) ℂ := ⟨Matrix.fromBlocks (V j).val 0 0 (U j).val, fromBlocks_unitary (V j) (U j)⟩
    let H : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := W.val * matrixSelfAdjointDilation X * W.valᴴ
    let K : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := matrixSelfAdjointDilation X
    have hK : K.IsHermitian := matrixSelfAdjointDilation_isHermitian X
    have hH : H.IsHermitian := by
      show (W.val * K * W.valᴴ)ᴴ = W.val * K * W.valᴴ
      simp [Matrix.conjTranspose_mul, hK.eq, Matrix.mul_assoc]
    have hco := rectHSNorm_signedSpectral_sub_coarea' r hdim_sum hH hK a (2 * a) ha.le hab.le
    have hcfc_H : ∀ s, cfc (signedSpectralStep s) H = W.val * cfc (signedSpectralStep s) K * W.valᴴ := fun s => by
      have hW_star : W.valᴴ = star W.val := (Matrix.star_eq_conjTranspose W.val).symm
      have hcomm : W.val * K = H * W.val := by
        have hW2 : W.valᴴ * W.val = 1 := by simpa [Matrix.star_eq_conjTranspose] using W.prop.1
        simp only [H, K, Matrix.mul_assoc, hW2, Matrix.mul_one]
      have hint := matrix_cfc_intertwine hH hK (signedSpectralStep s) W.val hcomm.symm
      have hW3 : W.val * W.valᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using W.prop.2
      calc cfc (signedSpectralStep s) H
          = cfc (signedSpectralStep s) H * (W.val * W.valᴴ) := by rw [hW3, Matrix.mul_one]
        _ = (cfc (signedSpectralStep s) H * W.val) * W.valᴴ := by rw [Matrix.mul_assoc]
        _ = W.val * cfc (signedSpectralStep s) K * W.valᴴ := by rw [hint, Matrix.mul_assoc]
    have hpt_eq : ∀ s ∈ Set.uIoc a (2 * a),
        rectHSNorm r ((V j).val * matrixThresholdPolar X s - matrixThresholdPolar X s * (U j).val) ^ 2 =
          (1 / 2 : ℝ) * rectHSNorm r (cfc (signedSpectralStep s) H - cfc (signedSpectralStep s) K) ^ 2 := by
      intro s hs
      have hs0 : 0 < s := by
        rw [Set.uIoc_of_le hab.le] at hs
        exact ha.trans hs.1
      rw [hcfc_H s, ← matrixSelfAdjointDilation_thresholdPolar_pos X hs0]
      have hconj : W.val * matrixSelfAdjointDilation (matrixThresholdPolar X s) * W.valᴴ -
          matrixSelfAdjointDilation (matrixThresholdPolar X s) =
          matrixSelfAdjointDilation ((V j).val * matrixThresholdPolar X s * (U j).valᴴ -
            matrixThresholdPolar X s) := by
        rw [matrixSelfAdjointDilation_unitary_conj (V j) (U j)]
        ext p q; cases p <;> cases q <;> simp [matrixSelfAdjointDilation]
      rw [hconj, rectHSNorm_selfAdjointDilation_sq]
      have hmulU : rectHSNorm r ((V j).val * matrixThresholdPolar X s * (U j).valᴴ -
          matrixThresholdPolar X s) =
          rectHSNorm r ((V j).val * matrixThresholdPolar X s - matrixThresholdPolar X s * (U j).val) := by
        rw [← rectHSNorm_mul_unitary r _ (U j), Matrix.sub_mul, Matrix.mul_assoc ((V j).val * _)]
        have hU1 : (U j).valᴴ * (U j).val = 1 := by simpa [Matrix.star_eq_conjTranspose] using (U j).prop.1
        rw [hU1, Matrix.mul_one]
      rw [hmulU]; ring
    have hint_half : IntervalIntegrable (fun s => (1 / 2 : ℝ) *
        rectHSNorm r (cfc (signedSpectralStep s) H - cfc (signedSpectralStep s) K) ^ 2) volume a (2 * a) :=
      hco.1.const_mul (1 / 2)
    have hint_j : IntervalIntegrable (fun s => rectHSNorm r ((V j).val * matrixThresholdPolar X s -
        matrixThresholdPolar X s * (U j).val) ^ 2) volume a (2 * a) :=
      hint_half.congr (fun s hs => (hpt_eq s hs).symm)
    refine ⟨hint_j, ?_⟩
    have hEqInt : (∫ s in a..(2 * a), rectHSNorm r ((V j).val * matrixThresholdPolar X s -
        matrixThresholdPolar X s * (U j).val) ^ 2) =
        (1 / 2 : ℝ) * ∫ s in a..(2 * a), rectHSNorm r (cfc (signedSpectralStep s) H -
          cfc (signedSpectralStep s) K) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs => hpt_eq s hs)
    have hHK_norm : rectHSNorm r (H - K) ≤ 2 * rectHSNorm r ((V j).val * X - X * (U j).val) := by
      have hHK_eq : H - K = matrixSelfAdjointDilation ((V j).val * X * (U j).valᴴ - X) := by
        rw [show H = matrixSelfAdjointDilation ((V j).val * X * (U j).valᴴ) from
          matrixSelfAdjointDilation_unitary_conj (V j) (U j) X]
        ext p q; cases p <;> cases q <;> simp [K, matrixSelfAdjointDilation]
      rw [hHK_eq]
      have hsq : rectHSNorm r (matrixSelfAdjointDilation ((V j).val * X * (U j).valᴴ - X)) ^ 2 =
          2 * rectHSNorm r ((V j).val * X - X * (U j).val) ^ 2 := by
        rw [rectHSNorm_selfAdjointDilation_sq]
        have hmulU : rectHSNorm r ((V j).val * X * (U j).valᴴ - X) =
            rectHSNorm r ((V j).val * X - X * (U j).val) := by
          rw [← rectHSNorm_mul_unitary r _ (U j), Matrix.sub_mul, Matrix.mul_assoc ((V j).val * X)]
          have hU1 : (U j).valᴴ * (U j).val = 1 := by simpa [Matrix.star_eq_conjTranspose] using (U j).prop.1
          rw [hU1, Matrix.mul_one]
        rw [hmulU]
      nlinarith [rectHSNorm_nonneg r (matrixSelfAdjointDilation ((V j).val * X * (U j).valᴴ - X)),
        rectHSNorm_nonneg r ((V j).val * X - X * (U j).val),
        sq_nonneg (rectHSNorm r ((V j).val * X - X * (U j).val))]
    rw [hEqInt]
    linarith [hco.2, hHK_norm]
  -- Sum over j : Fin h and multiply by lazyMarkovWeight h
  have hent_int : IntervalIntegrable (fun s => matrixIntertwiningEnergy r U V (matrixThresholdPolar X s))
      volume a (2 * a) := by
    unfold matrixIntertwiningEnergy
    refine IntervalIntegrable.const_mul ?_ _
    convert IntervalIntegrable.sum (s := Finset.univ)
      (f := fun j s => rectHSNorm r ((V j).val * matrixThresholdPolar X s -
        matrixThresholdPolar X s * (U j).val) ^ 2) (fun j _ => (hcoord j).1) using 1
    ext s; simp
  obtain ⟨b, hb, havg⟩ := exists_le_intervalIntegral_average hab hent_int
  refine ⟨b, hb, havg.trans ?_⟩
  rw [show 2 * a - a = a by ring]
  refine div_le_div_of_nonneg_right ?_ ha.le
  have hint_sum : (∫ s in a..(2 * a), matrixIntertwiningEnergy r U V (matrixThresholdPolar X s)) ≤
      4 * (lazyMarkovWeight h * ∑ j : Fin h, rectHSNorm r ((V j).val * X - X * (U j).val)) := by
    unfold matrixIntertwiningEnergy
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finset_sum (fun j _ => (hcoord j).1)]
    have hle := Finset.sum_le_sum (s := Finset.univ) fun j _ => (hcoord j).2
    rw [← Finset.mul_sum] at hle
    have h1 := mul_le_mul_of_nonneg_left hle (lazyMarkovWeight_nonneg h)
    linarith
  -- Cauchy-Schwarz: lazyMarkovWeight h * ∑_j e_j ≤ (1/2) * √(matrixIntertwiningEnergy r U V X)
  have hcs_h : lazyMarkovWeight h * (∑ j : Fin h, rectHSNorm r ((V j).val * X - X * (U j).val)) ≤
      (1 / 2 : ℝ) * Real.sqrt (matrixIntertwiningEnergy r U V X) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin h)))
      (f := fun _ : Fin h => (1 : ℝ))
      (g := fun j : Fin h => rectHSNorm r ((V j).val * X - X * (U j).val))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h1
    have hsum_nonneg : 0 ≤ ∑ j : Fin h, rectHSNorm r ((V j).val * X - X * (U j).val) :=
      Finset.sum_nonneg fun j _ => rectHSNorm_nonneg r _
    have hE_nonneg : 0 ≤ matrixIntertwiningEnergy r U V X :=
      mul_nonneg (lazyMarkovWeight_nonneg h) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    apply (sq_le_sq₀ (mul_nonneg (lazyMarkovWeight_nonneg h) hsum_nonneg)
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hE_nonneg, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    unfold matrixIntertwiningEnergy
    have hwt : lazyMarkovWeight h ^ 2 * (h : ℝ) = (1 / 4 : ℝ) * lazyMarkovWeight h := by
      have hh : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
      unfold lazyMarkovWeight; field_simp
    calc lazyMarkovWeight h ^ 2 * (∑ j : Fin h, rectHSNorm r ((V j).val * X - X * (U j).val)) ^ 2
        ≤ lazyMarkovWeight h ^ 2 * ((h : ℝ) * ∑ j : Fin h, rectHSNorm r ((V j).val * X - X * (U j).val) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (lazyMarkovWeight h ^ 2 * (h : ℝ)) * ∑ j : Fin h, rectHSNorm r ((V j).val * X - X * (U j).val) ^ 2 := by
          ring
      _ = (1 / 4 : ℝ) * (lazyMarkovWeight h * ∑ j : Fin h, rectHSNorm r ((V j).val * X - X * (U j).val) ^ 2) := by
          rw [hwt]; ring
  linarith

end ThresholdPolar

end MIPStar.Connes.MatrixKit

namespace MIPStar.Connes.AltPort

export MatrixKit (
  signedSpectralStep
  matrixUpperSpectralProjection matrixUpperSpectralProjection_projection
  matrixRealSupport_mul_upperSpectralProjection
  matrixThresholdPolar matrixThresholdPolar_initial matrixThresholdPolar_partialIsometry
  exists_matrixThresholdPolar_energy_le
)

end MIPStar.Connes.AltPort
