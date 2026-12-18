/- MatrixKit: derived from Gao-Yu-Zhi, explicit-linear-system-game-formalization,
   https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization
   commit 714041680d5a7125d0f475d63241e433fce65713.  Rewritten against Mathlib by
   an AI agent with their files in view; many lines coincide with theirs.  Not
   independent work.  See third_party/gao-yu-zhi/README.md. -/
module

public import GaoYuZhi.MatrixKit.Extras

/-!
# MatrixKit.Cheeger — Mathlib-native discrete Cheeger, scalar-gap partitions, & corner mixing

Replaces 21 GYZ-derived `AltPort` modules (`FiniteWeightedEnergy` through
`MatrixScalarMixingError`) with a single Mathlib-native file:
1. Frame lifting (`matrixFrameLift` & reducing corner frames)
2. Discrete finite Cheeger inequality (`λ₂ ≥ α²`) and matrix/corner Cheeger
3. `MatrixScalarGapPartition`, rank-1 refinement, and nonzero filtering
4. `matrixPartitionScalarAlgebra` and Markov-power bimodularity / self-adjointness
5. Positive operator decay on invariant subspaces, corner Markov decay, and
   `matrixScalarMixingError`
-/

@[expose] public section

namespace MIPStar.Connes.MatrixKit

open Finset MeasureTheory Set
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra
open scoped AltPort.CPCompat

/-! ## 1. Frame Lifting -/

section FrameLift

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
noncomputable def matrixFrameLift (F : Matrix ι κ ℂ) (X : Matrix κ κ ℂ) : Matrix ι ι ℂ :=
  F * X * Fᴴ

omit [DecidableEq ι] in
theorem matrixFrameLift_mul {F : Matrix ι κ ℂ} (hF : Fᴴ * F = 1) (X Y : Matrix κ κ ℂ) :
    matrixFrameLift F X * matrixFrameLift F Y = matrixFrameLift F (X * Y) := by
  simp only [matrixFrameLift, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Fᴴ F, hF, Matrix.one_mul]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem matrixFrameLift_star (F : Matrix ι κ ℂ) (X : Matrix κ κ ℂ) :
    (matrixFrameLift F X)ᴴ = matrixFrameLift F Xᴴ := by
  simp only [matrixFrameLift, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem matrixFrameLift_add (F : Matrix ι κ ℂ) (X Y : Matrix κ κ ℂ) :
    matrixFrameLift F (X + Y) = matrixFrameLift F X + matrixFrameLift F Y := by
  simp only [matrixFrameLift, Matrix.mul_add, Matrix.add_mul]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem matrixFrameLift_sub (F : Matrix ι κ ℂ) (X Y : Matrix κ κ ℂ) :
    matrixFrameLift F (X - Y) = matrixFrameLift F X - matrixFrameLift F Y := by
  simp only [matrixFrameLift, Matrix.mul_sub, Matrix.sub_mul]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem matrixFrameLift_smul (F : Matrix ι κ ℂ) (c : ℂ) (X : Matrix κ κ ℂ) :
    matrixFrameLift F (c • X) = c • matrixFrameLift F X := by
  simp only [matrixFrameLift, Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem matrixFrameLift_one (F : Matrix ι κ ℂ) : matrixFrameLift F 1 = F * Fᴴ := by
  simp only [matrixFrameLift, Matrix.mul_one]

omit [DecidableEq ι] in
theorem matrixFrameLift_trace (r : ℕ) {F : Matrix ι κ ℂ} (hF : Fᴴ * F = 1) (X : Matrix κ κ ℂ) :
    matrixTraceReal r (matrixFrameLift F X) = matrixTraceReal r X := by
  rw [matrixFrameLift, matrixTraceReal_mul_comm r (F * X) Fᴴ, ← Matrix.mul_assoc, hF, Matrix.one_mul]

omit [DecidableEq ι] in
theorem matrixFrameLift_hsNorm (r : ℕ) {F : Matrix ι κ ℂ} (hF : Fᴴ * F = 1) (X : Matrix κ κ ℂ) :
    rectHSNorm r (matrixFrameLift F X) = rectHSNorm r X := by
  classical
  rw [matrixFrameLift, rectHSNorm_mul_frame_adjoint r hF, rectHSNorm_frame_mul r hF]

omit [DecidableEq ι] [DecidableEq κ] in
theorem matrixFrameLift_compression (F : Matrix ι κ ℂ) (X : Matrix ι ι ℂ) :
    matrixFrameLift F (Fᴴ * X * F) = (F * Fᴴ) * X * (F * Fᴴ) := by
  simp only [matrixFrameLift, Matrix.mul_assoc]

theorem matrixFrameCompression_gram_le_one {q : Matrix ι ι ℂ} (hq : IsStarProjection q)
    {F : Matrix ι κ ℂ} (hFi : Fᴴ * F = 1) (hFf : F * Fᴴ = q) (U : Matrix.unitaryGroup ι ℂ) :
    (Fᴴ * U.val * F)ᴴ * (Fᴴ * U.val * F) ≤ 1 := by
  have hgram : (Fᴴ * U.val * F)ᴴ * (Fᴴ * U.val * F) = (U.val * F)ᴴ * q * (U.val * F) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F Fᴴ, hFf]
  have hle : (U.val * F)ᴴ * q * (U.val * F) ≤ (U.val * F)ᴴ * (1 : Matrix ι ι ℂ) * (U.val * F) := by
    have hps := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hq.le_one)).conjTranspose_mul_mul_same (U.val * F)
    apply sub_nonneg.mp
    have he : (U.val * F)ᴴ * (1 : Matrix ι ι ℂ) * (U.val * F) - (U.val * F)ᴴ * q * (U.val * F) =
        (U.val * F)ᴴ * (1 - q) * (U.val * F) := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [he]; exact hps.nonneg
  have hone : (U.val * F)ᴴ * (1 : Matrix ι ι ℂ) * (U.val * F) = 1 := by
    rw [Matrix.mul_one, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ U.val]
    have hU : U.valᴴ * U.val = 1 := by simpa [Matrix.star_eq_conjTranspose] using U.prop.1
    rw [hU, Matrix.one_mul, hFi]
  rw [hgram, ← hone]
  exact hle

end FrameLift

/-! ## 2. Discrete Finite Cheeger Inequality & Matrix Corner Cheeger -/

section DiscreteCheeger

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem finite_cheeger_nonneg_support (w : ι → ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hrow : ∀ i, ∑ j, w i j ≤ 1 / 4) (hcol : ∀ j, ∑ i, w i j ≤ 1 / 4)
    {α : ℝ} (hα : 0 ≤ α)
    (hcut : ∀ S : Finset ι, 2 * S.card ≤ Fintype.card ι →
      α * (S.card : ℝ) ≤ ∑ i, ∑ j, w i j * ((if i ∈ S then (1 : ℝ) else 0) - (if j ∈ S then 1 else 0)) ^ 2)
    (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hsupp : 2 * (Finset.univ.filter fun i => 0 < g i).card ≤ Fintype.card ι) :
    α ^ 2 * (∑ i, g i ^ 2) ≤ ∑ i, ∑ j, w i j * (g i - g j) ^ 2 := by
  -- Layer-cake representation of ∑ w i j |g i ^ 2 - g j ^ 2| via upper level sets S_t = {i | t ≤ g i ^ 2}
  set E := ∑ i, ∑ j, w i j * (g i - g j) ^ 2
  set M := ∑ i, g i ^ 2
  set V := ∑ i, ∑ j, w i j * |g i ^ 2 - g j ^ 2|
  -- Step A: Upper bound V^2 ≤ E * M by Cauchy-Schwarz
  have hcs : V ^ 2 ≤ E * M := by
    have hprod := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (ι × ι)))
      (f := fun p : ι × ι => Real.sqrt (w p.1 p.2) * |g p.1 - g p.2|)
      (g := fun p : ι × ι => Real.sqrt (w p.1 p.2) * (g p.1 + g p.2))
    have hL : ∑ p : ι × ι, (Real.sqrt (w p.1 p.2) * |g p.1 - g p.2|) *
        (Real.sqrt (w p.1 p.2) * (g p.1 + g p.2)) = V := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h1 : (Real.sqrt (w i j) * |g i - g j|) * (Real.sqrt (w i j) * (g i + g j)) =
          (Real.sqrt (w i j) * Real.sqrt (w i j)) * (|g i - g j| * (g i + g j)) := by ring
      rw [h1, Real.mul_self_sqrt (hw i j), ← abs_of_nonneg (add_nonneg (hg i) (hg j)), ← abs_mul]
      congr 2; ring
    have hR1 : ∑ p : ι × ι, (Real.sqrt (w p.1 p.2) * |g p.1 - g p.2|) ^ 2 = E := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw i j), sq_abs]
    have hR2 : ∑ p : ι × ι, (Real.sqrt (w p.1 p.2) * (g p.1 + g p.2)) ^ 2 ≤ M := by
      rw [Fintype.sum_prod_type]
      have hstep : ∑ i, ∑ j, (Real.sqrt (w i j) * (g i + g j)) ^ 2 ≤
          2 * (∑ i, ∑ j, w i j * g i ^ 2) + 2 * (∑ i, ∑ j, w i j * g j ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [mul_pow, Real.sq_sqrt (hw i j)]
        nlinarith [hw i j, sq_nonneg (g i - g j)]
      have hrow_sum : ∑ i, ∑ j, w i j * g i ^ 2 ≤ (1 / 4 : ℝ) * M := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg (g i))
      have hcol_sum : ∑ i, ∑ j, w i j * g j ^ 2 ≤ (1 / 4 : ℝ) * M := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg (g j))
      linarith
    rw [hL, hR1] at hprod
    have hE0 : 0 ≤ E := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hw i j) (sq_nonneg _)
    exact hprod.trans (mul_le_mul_of_nonneg_left hR2 hE0)
  -- Step B: Lower bound α * M ≤ V via finite level-set telescoping (no integration needed!)
  -- Sort values by taking all distinct squares in a Finset, or even simpler: integrate over [0, B]
  -- where B = M + 1!
  have hlower : α * M ≤ V := by
    let B : ℝ := M + 1
    have hB : 0 ≤ B := by positivity
    have hleB : ∀ i, g i ^ 2 ≤ B := fun i => by
      have := Finset.single_le_sum (f := fun k => g k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      linarith
    have hint_step : ∀ x y : ℝ, IntervalIntegrable (fun t => (spectralStep t x - spectralStep t y) ^ 2) volume 0 B := fun x y => by
      have hmeas : ∀ z, AEStronglyMeasurable (fun t => spectralStep t z) (volume.restrict (Set.uIoc 0 B)) := fun z => by
        have hfn : (fun t => spectralStep t z) = Set.indicator (Set.Iic z) (fun _ => (1 : ℝ)) := by
          ext t; simp [spectralStep, Set.indicator, Set.mem_Iic]
        rw [hfn, Set.uIoc]
        exact ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Iic).aestronglyMeasurable
      rw [intervalIntegrable_iff]
      refine (integrableOn_const (C := (4 : ℝ)) (hs := by rw [Set.uIoc]; exact measure_Ioc_lt_top.ne)).mono'
        (((hmeas x).sub (hmeas y)).pow 2) (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have hb : ∀ z, |spectralStep t z| ≤ 1 := fun z => by unfold spectralStep; split_ifs <;> norm_num
      have h3 := abs_sub (spectralStep t x) (spectralStep t y)
      nlinarith [abs_nonneg (spectralStep t x - spectralStep t y), hb x, hb y]
    have hint_single : ∀ x : ℝ, IntervalIntegrable (fun t => spectralStep t x) volume 0 B := fun x => by
      have hfn : (fun t => spectralStep t x) = Set.indicator (Set.Iic x) (fun _ => (1 : ℝ)) := by
        ext t; simp [spectralStep, Set.indicator, Set.mem_Iic]
      rw [intervalIntegrable_iff, hfn, Set.uIoc]
      exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Iic
    have hsingle_val : ∀ i, (∫ t in (0 : ℝ)..B, spectralStep t (g i ^ 2)) = g i ^ 2 := fun i => by
      have h0 : 0 ≤ g i ^ 2 := sq_nonneg (g i)
      have hB' : g i ^ 2 ≤ B := hleB i
      rw [intervalIntegral.integral_of_le hB]
      have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) B,
          spectralStep t (g i ^ 2) = Set.indicator (Set.Ioc 0 (g i ^ 2)) (fun _ => (1 : ℝ)) t := by
        intro t ht
        by_cases hle : t ≤ g i ^ 2
        · simp [spectralStep, hle, Set.indicator, Set.mem_Ioc, ht.1]
        · simp [spectralStep, hle, Set.indicator, Set.mem_Ioc]
      rw [setIntegral_congr_fun measurableSet_Ioc hpt,
        setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hB'),
        setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal h0]
    have hdiff_val : ∀ i j, (∫ t in (0 : ℝ)..B, (spectralStep t (g i ^ 2) - spectralStep t (g j ^ 2)) ^ 2) =
        |g i ^ 2 - g j ^ 2| := fun i j => by
      have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) B,
          (spectralStep t (g i ^ 2) - spectralStep t (g j ^ 2)) ^ 2 =
            Set.indicator (Set.Ioc (min (g i ^ 2) (g j ^ 2)) (max (g i ^ 2) (g j ^ 2)))
              (fun _ => (1 : ℝ)) t := by
        intro t _
        by_cases h1 : t ≤ g i ^ 2 <;> by_cases h2 : t ≤ g j ^ 2
        · have hnot : t ∉ Set.Ioc (min (g i ^ 2) (g j ^ 2)) (max (g i ^ 2) (g j ^ 2)) :=
            fun h => not_lt_of_ge (le_min h1 h2) h.1
          simp [spectralStep, h1, h2]
        · have hmem : t ∈ Set.Ioc (min (g i ^ 2) (g j ^ 2)) (max (g i ^ 2) (g j ^ 2)) :=
            ⟨(min_le_right _ _).trans_lt (not_le.mp h2), h1.trans (le_max_left _ _)⟩
          simp [spectralStep, h1, h2, Set.indicator_of_mem hmem]
        · have hmem : t ∈ Set.Ioc (min (g i ^ 2) (g j ^ 2)) (max (g i ^ 2) (g j ^ 2)) :=
            ⟨(min_le_left _ _).trans_lt (not_le.mp h1), h2.trans (le_max_right _ _)⟩
          simp [spectralStep, h1, h2, Set.indicator_of_mem hmem]
        · have hnot : t ∉ Set.Ioc (min (g i ^ 2) (g j ^ 2)) (max (g i ^ 2) (g j ^ 2)) :=
            fun h => not_lt_of_ge h.2 (max_lt (not_le.mp h1) (not_le.mp h2))
          simp [spectralStep, h1, h2]
      rw [intervalIntegral.integral_of_le hB, setIntegral_congr_fun measurableSet_Ioc hpt,
        setIntegral_indicator measurableSet_Ioc]
      have hsub : Set.Ioc (min (g i ^ 2) (g j ^ 2)) (max (g i ^ 2) (g j ^ 2)) ⊆ Set.Ioc 0 B :=
        Set.Ioc_subset_Ioc (le_min (sq_nonneg _) (sq_nonneg _)) (max_le (hleB i) (hleB j))
      rw [Set.inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
        Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr min_le_max)]
      rcases le_total (g i ^ 2) (g j ^ 2) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    have hLHS : α * M = ∫ t in (0 : ℝ)..B, α * ∑ i, spectralStep t (g i ^ 2) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finset_sum (fun i _ => hint_single (g i ^ 2))]
      simp only [hsingle_val, M]
    have hi1 : ∀ i, IntervalIntegrable (fun t => ∑ j, w i j * (spectralStep t (g i ^ 2) - spectralStep t (g j ^ 2)) ^ 2) volume 0 B := fun i => by
      convert IntervalIntegrable.sum (s := Finset.univ)
        (f := fun j t => w i j * (spectralStep t (g i ^ 2) - spectralStep t (g j ^ 2)) ^ 2)
        (fun j _ => (hint_step _ _).const_mul _) using 1
      ext t; simp
    have hRHS : V = ∫ t in (0 : ℝ)..B, ∑ i, ∑ j, w i j * (spectralStep t (g i ^ 2) - spectralStep t (g j ^ 2)) ^ 2 := by
      rw [intervalIntegral.integral_finset_sum (fun i _ => hi1 i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finset_sum (fun j _ => (hint_step _ _).const_mul _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul, hdiff_val]
    rw [hLHS, hRHS]
    have hi_lhs : IntervalIntegrable (fun t => α * ∑ i, spectralStep t (g i ^ 2)) volume 0 B := by
      refine IntervalIntegrable.const_mul ?_ α
      convert IntervalIntegrable.sum (s := Finset.univ)
        (f := fun i t => spectralStep t (g i ^ 2)) (fun i _ => hint_single _) using 1
      ext t; simp
    have hi_rhs : IntervalIntegrable (fun t => ∑ i, ∑ j, w i j * (spectralStep t (g i ^ 2) - spectralStep t (g j ^ 2)) ^ 2) volume 0 B := by
      convert IntervalIntegrable.sum (s := Finset.univ)
        (f := fun i t => ∑ j, w i j * (spectralStep t (g i ^ 2) - spectralStep t (g j ^ 2)) ^ 2)
        (fun i _ => hi1 i) using 1
      ext t; simp
    rw [intervalIntegral.integral_of_le hB, intervalIntegral.integral_of_le hB]
    refine setIntegral_mono_on hi_lhs.1 hi_rhs.1 measurableSet_Ioc fun t ht => ?_
    have htpos : 0 < t := ht.1
    let S : Finset ι := Finset.univ.filter (fun i => t ≤ g i ^ 2)
    have hSsub : S ⊆ Finset.univ.filter (fun i => 0 < g i) := by
      intro i hi
      have hti : t ≤ g i ^ 2 := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      by_contra hle
      have h0 : g i = 0 := le_antisymm (not_lt.mp hle) (hg i)
      rw [h0, zero_pow (by decide : 2 ≠ 0)] at hti
      linarith
    have hScard : 2 * S.card ≤ Fintype.card ι :=
      (Nat.mul_le_mul_left 2 (Finset.card_le_card hSsub)).trans hsupp
    have hcutS := hcut S hScard
    have hsumS : ∑ i, spectralStep t (g i ^ 2) = (S.card : ℝ) := by
      have : ∀ i, spectralStep t (g i ^ 2) = if i ∈ S then 1 else 0 := fun i => by
        simp [spectralStep, S]
      simp [this]
    have hstepS : ∀ i, spectralStep t (g i ^ 2) = if i ∈ S then 1 else 0 := fun i => by
      simp [spectralStep, S]
    rw [hsumS]
    simp only [hstepS]
    exact hcutS
  -- Combine α * M ≤ V and V^2 ≤ E * M
  by_cases hM : M = 0
  · rw [hM, mul_zero]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hw i j) (sq_nonneg _)
  · have hMpos : 0 < M := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hM)
    have hsq : (α * M) ^ 2 ≤ E * M :=
      ((sq_le_sq₀ (mul_nonneg hα hMpos.le) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hw i j) (abs_nonneg _))).mpr hlower).trans hcs
    have hmul : α ^ 2 * M * M ≤ E * M := by nlinarith
    exact le_of_mul_le_mul_right hmul hMpos

private theorem finite_cheeger_full (w : ι → ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hrow : ∀ i, ∑ j, w i j ≤ 1 / 4) (hcol : ∀ j, ∑ i, w i j ≤ 1 / 4)
    {α : ℝ} (hα : 0 ≤ α)
    (hcut : ∀ S : Finset ι, 2 * S.card ≤ Fintype.card ι →
      α * (S.card : ℝ) ≤ ∑ i, ∑ j, w i j * ((if i ∈ S then (1 : ℝ) else 0) - (if j ∈ S then 1 else 0)) ^ 2)
    (a : ι → ℝ) :
    ∃ m : ℝ, α ^ 2 * (∑ i, (a i - m) ^ 2) ≤ ∑ i, ∑ j, w i j * (a i - a j) ^ 2 := by
  obtain ⟨m, hlt, hgt⟩ := exists_finite_median a
  refine ⟨m, ?_⟩
  let gpos : ι → ℝ := fun i => max (a i - m) 0
  let gneg : ι → ℝ := fun i => max (m - a i) 0
  have hpos_supp : 2 * (Finset.univ.filter fun i => 0 < gpos i).card ≤ Fintype.card ι := by
    have heq : (Finset.univ.filter fun i => 0 < gpos i) = Finset.univ.filter (fun i => m < a i) := by
      ext i; simp [gpos]
    rwa [heq]
  have hneg_supp : 2 * (Finset.univ.filter fun i => 0 < gneg i).card ≤ Fintype.card ι := by
    have heq : (Finset.univ.filter fun i => 0 < gneg i) = Finset.univ.filter (fun i => a i < m) := by
      ext i; simp [gneg]
    rwa [heq]
  have h1 := finite_cheeger_nonneg_support w hw hrow hcol hα hcut gpos (fun i => le_max_right _ _) hpos_supp
  have h2 := finite_cheeger_nonneg_support w hw hrow hcol hα hcut gneg (fun i => le_max_right _ _) hneg_supp
  have hsq_split : ∑ i, (a i - m) ^ 2 = (∑ i, gpos i ^ 2) + ∑ i, gneg i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total m (a i) with h | h
    · simp [gpos, gneg, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    · simp [gpos, gneg, max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  have hdiff_split : (∑ i, ∑ j, w i j * (gpos i - gpos j) ^ 2) +
      (∑ i, ∑ j, w i j * (gneg i - gneg j) ^ 2) ≤ ∑ i, ∑ j, w i j * (a i - a j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpt : (gpos i - gpos j) ^ 2 + (gneg i - gneg j) ^ 2 ≤ (a i - a j) ^ 2 := by
      rcases le_total m (a i) with hi | hi <;> rcases le_total m (a j) with hj | hj
      · simp [gpos, gneg, max_eq_left (sub_nonneg.mpr hi), max_eq_right (sub_nonpos.mpr hi),
          max_eq_left (sub_nonneg.mpr hj), max_eq_right (sub_nonpos.mpr hj)]
      · simp [gpos, gneg, max_eq_left (sub_nonneg.mpr hi), max_eq_right (sub_nonpos.mpr hi),
          max_eq_right (sub_nonpos.mpr hj), max_eq_left (sub_nonneg.mpr hj)]
        nlinarith [sub_nonneg.mpr hi, sub_nonneg.mpr hj]
      · simp [gpos, gneg, max_eq_right (sub_nonpos.mpr hi), max_eq_left (sub_nonneg.mpr hi),
          max_eq_left (sub_nonneg.mpr hj), max_eq_right (sub_nonpos.mpr hj)]
        nlinarith [sub_nonneg.mpr hi, sub_nonneg.mpr hj]
      · simp [gpos, gneg, max_eq_right (sub_nonpos.mpr hi), max_eq_left (sub_nonneg.mpr hi),
          max_eq_right (sub_nonpos.mpr hj), max_eq_left (sub_nonneg.mpr hj)]
        exact le_of_eq (by ring)
    nlinarith [hw i j]
  rw [hsq_split, mul_add]
  linarith

private theorem matrixCoordinateEnergy_full_cheeger_hermitian {d h : ℕ} [NeZero d] [NeZero h]
    (U : Fin h → UnitaryMatrix d) {α : ℝ} (hα : 0 ≤ α)
    (hexpand : ∀ p : CMatrix d, IsStarProjection p → 2 * p.rank ≤ d →
      α * matrixTraceReal d p ≤ matrixCoordinateEnergy U p)
    {X : CMatrix d} (hX : X.IsHermitian) :
    α ^ 2 * hsNorm (X - normalizedTrace X • 1) ^ 2 ≤ matrixCoordinateEnergy U X := by
  set V : UnitaryMatrix d := hX.eigenvectorUnitary
  let a : Fin d → ℝ := hX.eigenvalues
  have hXspec : X = V.val * Matrix.diagonal (fun i => (a i : ℂ)) * V.valᴴ := by
    simpa [V, a, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hX.spectral_theorem
  let W : Fin h → UnitaryMatrix d := fun j => V⁻¹ * U j * V
  let w : Fin d → Fin d → ℝ := fun p q =>
    lazyMarkovWeight h * ∑ j : Fin h, ‖(W j).val p q‖ ^ 2
  have hw : ∀ p q, 0 ≤ w p q := fun p q =>
    mul_nonneg (lazyMarkovWeight_nonneg h) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hrow : ∀ p, ∑ q, w p q ≤ 1 / 4 := fun p => by
    have hsum : ∑ q, w p q = lazyMarkovWeight h * ∑ j : Fin h, ∑ q, ‖(W j).val p q‖ ^ 2 := by
      simp only [w, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hunit : ∀ j : Fin h, ∑ q, ‖(W j).val p q‖ ^ 2 = 1 := fun j => by
      have h1 : ((W j).val * (W j).valᴴ) p p = 1 := by
        have hW : (W j).val * (W j).valᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using (W j).prop.2
        rw [hW, Matrix.one_apply_eq]
      have hre := congrArg Complex.re h1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re,
        Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re] at hre
      exact hre
    rw [hsum]; simp only [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hwh : lazyMarkovWeight h * (h : ℝ) = 1 / 4 := by
      have hh : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
      unfold lazyMarkovWeight; field_simp
    linarith
  have hcol : ∀ q, ∑ p, w p q ≤ 1 / 4 := fun q => by
    have hsum : ∑ p, w p q = lazyMarkovWeight h * ∑ j : Fin h, ∑ p, ‖(W j).val p q‖ ^ 2 := by
      simp only [w, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hunit : ∀ j : Fin h, ∑ p, ‖(W j).val p q‖ ^ 2 = 1 := fun j => by
      have h1 : ((W j).valᴴ * (W j).val) q q = 1 := by
        have hW : (W j).valᴴ * (W j).val = 1 := by simpa [Matrix.star_eq_conjTranspose] using (W j).prop.1
        rw [hW, Matrix.one_apply_eq]
      have hre := congrArg Complex.re h1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re,
        Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at hre
      exact hre
    rw [hsum]; simp only [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hwh : lazyMarkovWeight h * (h : ℝ) = 1 / 4 := by
      have hh : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
      unfold lazyMarkovWeight; field_simp
    linarith
  -- Energy formula for any real diagonal conjugated by V
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have henergy_diag : ∀ f : Fin d → ℝ,
      matrixCoordinateEnergy U (V.val * Matrix.diagonal (fun i => (f i : ℂ)) * V.valᴴ) =
        (∑ p, ∑ q, w p q * (f p - f q) ^ 2) / (d : ℝ) := fun f => by
    have hj : ∀ j : Fin h,
        hsNorm ((U j).val * (V.val * Matrix.diagonal (fun i => (f i : ℂ)) * V.valᴴ) -
          (V.val * Matrix.diagonal (fun i => (f i : ℂ)) * V.valᴴ) * (U j).val) ^ 2 =
        (∑ p, ∑ q, ‖(W j).val p q‖ ^ 2 * (f p - f q) ^ 2) / (d : ℝ) := fun j => by
      set D := Matrix.diagonal (fun i : Fin d => (f i : ℂ))
      have hconj : V.valᴴ * ((U j).val * (V.val * D * V.valᴴ) - (V.val * D * V.valᴴ) * (U j).val) * V.val =
          (W j).val * D - D * (W j).val := by
        have hV1 : V.valᴴ * V.val = 1 := by simpa [Matrix.star_eq_conjTranspose] using V.prop.1
        have hWdef : (W j).val = V.valᴴ * (U j).val * V.val := by
          simp [W, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
        rw [hWdef, Matrix.mul_sub, Matrix.sub_mul]
        simp only [Matrix.mul_assoc]
        have h1 : V.valᴴ * ((U j).val * (V.val * (D * (V.valᴴ * V.val)))) =
            V.valᴴ * ((U j).val * (V.val * D)) := by rw [hV1, Matrix.mul_one]
        have h2 : V.valᴴ * (V.val * (D * (V.valᴴ * ((U j).val * V.val)))) =
            D * (V.valᴴ * ((U j).val * V.val)) := by rw [← Matrix.mul_assoc V.valᴴ V.val, hV1, Matrix.one_mul]
        rw [h1, h2]
      have hnorm : hsNorm ((U j).val * (V.val * D * V.valᴴ) - (V.val * D * V.valᴴ) * (U j).val) =
          hsNorm ((W j).val * D - D * (W j).val) := by
        rw [← hconj]
        have h1 := hsNorm_mul_unitary (V.valᴴ * ((U j).val * (V.val * D * V.valᴴ) - (V.val * D * V.valᴴ) * (U j).val)) V
        have h2 := hsNorm_unitary_mul (V⁻¹) ((U j).val * (V.val * D * V.valᴴ) - (V.val * D * V.valᴴ) * (U j).val)
        rw [h1]; simpa [Matrix.star_eq_conjTranspose] using h2.symm
      rw [hnorm, ← rectHSNorm_eq_hsNorm, rectHSNorm_sq]
      congr 1
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      simp only [D, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
      have hfac : (W j).val p q * (f q : ℂ) - (f p : ℂ) * (W j).val p q =
          (W j).val p q * ((f q - f p : ℝ) : ℂ) := by push_cast; ring
      rw [hfac, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have : (f q - f p) ^ 2 = (f p - f q) ^ 2 := by ring
      rw [this]
    rw [matrixCoordinateEnergy]
    simp_rw [hj]
    rw [← Finset.sum_div, ← mul_div_assoc]
    congr 1
    calc lazyMarkovWeight h * ∑ j : Fin h, ∑ p : Fin d, ∑ q : Fin d, ‖(W j).val p q‖ ^ 2 * (f p - f q) ^ 2
        = ∑ j : Fin h, ∑ p : Fin d, ∑ q : Fin d, lazyMarkovWeight h * ‖(W j).val p q‖ ^ 2 * (f p - f q) ^ 2 := by
            simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ p : Fin d, ∑ j : Fin h, ∑ q : Fin d, lazyMarkovWeight h * ‖(W j).val p q‖ ^ 2 * (f p - f q) ^ 2 :=
            Finset.sum_comm
      _ = ∑ p : Fin d, ∑ q : Fin d, ∑ j : Fin h, lazyMarkovWeight h * ‖(W j).val p q‖ ^ 2 * (f p - f q) ^ 2 :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ p : Fin d, ∑ q : Fin d, w p q * (f p - f q) ^ 2 := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            simp only [w, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  -- Verify cut expansion hypothesis for w
  have hcut : ∀ S : Finset (Fin d), 2 * S.card ≤ Fintype.card (Fin d) →
      α * (S.card : ℝ) ≤ ∑ p, ∑ q, w p q * ((if p ∈ S then (1 : ℝ) else 0) - (if q ∈ S then 1 else 0)) ^ 2 := by
    intro S hScard
    have hP := hexpand (matrixBasisProjection V S) (matrixBasisProjection_isStarProjection V S)
      (by rw [matrixBasisProjection_rank]; simpa [Fintype.card_fin] using hScard)
    have htr : matrixTraceReal d (matrixBasisProjection V S) = (S.card : ℝ) / (d : ℝ) := by
      rw [matrixTraceReal_projection_rank d (matrixBasisProjection_isStarProjection V S),
        matrixBasisProjection_rank]
    have hbp : matrixBasisProjection V S =
        V.val * Matrix.diagonal (fun i => (((if i ∈ S then (1 : ℝ) else 0) : ℝ) : ℂ)) * V.valᴴ := by
      simp only [matrixBasisProjection, Matrix.star_eq_conjTranspose]
      apply congrArg (fun M => V.val * M * V.valᴴ)
      congr 1; ext i; split_ifs <;> simp
    rw [htr, hbp, henergy_diag (fun i => if i ∈ S then (1 : ℝ) else 0), ← mul_div_assoc] at hP
    exact (div_le_div_iff_of_pos_right hd_pos).mp hP
  obtain ⟨m, hm⟩ := finite_cheeger_full w hw hrow hcol hα hcut a
  -- Compare variance with ∑ (a i - m)^2
  have hvar : hsNorm (X - normalizedTrace X • 1) ^ 2 ≤ (∑ i, (a i - m) ^ 2) / (d : ℝ) := by
    have htrX : normalizedTrace X = ((∑ i, a i) / (d : ℝ) : ℝ) := by
      rw [normalizedTrace, hXspec, Matrix.trace_mul_cycle,
        show V.valᴴ * V.val = 1 by simpa [Matrix.star_eq_conjTranspose] using V.prop.1,
        Matrix.one_mul, Matrix.trace_diagonal]
      push_cast; rfl
    have hdiff : X - normalizedTrace X • 1 =
        V.val * Matrix.diagonal (fun i => ((a i - (∑ k, a k) / (d : ℝ)) : ℂ)) * V.valᴴ := by
      rw [htrX, hXspec]
      have h1 : (1 : CMatrix d) = V.val * Matrix.diagonal (fun _ => (1 : ℂ)) * V.valᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one]
        exact (by simpa [Matrix.star_eq_conjTranspose] using V.prop.2 : V.val * V.valᴴ = 1).symm
      conv_lhs => rw [h1]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    have hhs : hsNorm (X - normalizedTrace X • 1) ^ 2 =
        (∑ i, (a i - (∑ k, a k) / (d : ℝ)) ^ 2) / (d : ℝ) := by
      rw [hdiff]
      have hV1 := hsNorm_mul_unitary (V.val * Matrix.diagonal (fun i => ((a i - (∑ k, a k) / (d : ℝ)) : ℂ))) V⁻¹
      have hV2 := hsNorm_unitary_mul V (Matrix.diagonal (fun i => ((a i - (∑ k, a k) / (d : ℝ)) : ℂ)))
      have hEq : hsNorm (V.val * Matrix.diagonal (fun i => ((a i - (∑ k, a k) / (d : ℝ)) : ℂ)) * V.valᴴ) =
          hsNorm (Matrix.diagonal (fun i => ((a i - (∑ k, a k) / (d : ℝ)) : ℂ))) := by
        rw [show V.valᴴ = (V⁻¹).val by simp [Matrix.star_eq_conjTranspose], hV1, hV2]
      rw [hEq, ← rectHSNorm_eq_hsNorm, rectHSNorm_sq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.diagonal_apply_eq]
        rw [show ((a i - (∑ k, a k) / (d : ℝ)) : ℂ) = ((a i - (∑ k, a k) / (d : ℝ) : ℝ) : ℂ) by
          push_cast; rfl]
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · intro j _ hji; simp [hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hhs]
    refine div_le_div_of_nonneg_right ?_ hd_pos.le
    simpa [Fintype.card_fin] using finite_sum_sq_sub_mean_le a m
  have hEX : matrixCoordinateEnergy U X = (∑ p, ∑ q, w p q * (a p - a q) ^ 2) / (d : ℝ) := by
    rw [hXspec, henergy_diag]
  rw [hEX]
  calc α ^ 2 * hsNorm (X - normalizedTrace X • 1) ^ 2
      ≤ α ^ 2 * ((∑ i, (a i - m) ^ 2) / (d : ℝ)) := mul_le_mul_of_nonneg_left hvar (sq_nonneg α)
    _ = (α ^ 2 * ∑ i, (a i - m) ^ 2) / (d : ℝ) := by ring
    _ ≤ (∑ p, ∑ q, w p q * (a p - a q) ^ 2) / (d : ℝ) := div_le_div_of_nonneg_right hm hd_pos.le

private theorem matrixCoordinateEnergy_full_cheeger {d h : ℕ} [NeZero d] [NeZero h]
    (U : Fin h → UnitaryMatrix d) {α : ℝ} (hα : 0 ≤ α)
    (hexpand : ∀ p : CMatrix d, IsStarProjection p → 2 * p.rank ≤ d →
      α * matrixTraceReal d p ≤ matrixCoordinateEnergy U p)
    (X : CMatrix d) :
    α ^ 2 * hsNorm (X - normalizedTrace X • 1) ^ 2 ≤ matrixCoordinateEnergy U X := by
  let A : CMatrix d := (1 / 2 : ℂ) • (X + star X)
  let B : CMatrix d := (-(1 / 2 : ℂ)) • Complex.I • (X - star X)
  have hA : IsSelfAdjoint A := by
    change star A = A
    simp only [A, star_smul, star_add, star_star, star_div₀, star_one, star_ofNat]
    rw [add_comm]
  have hB : IsSelfAdjoint B := by
    change star B = B
    ext i j
    simp only [B, Matrix.star_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      map_mul, map_neg, map_div₀, map_one, map_ofNat, map_sub, Complex.star_def,
      Complex.conj_I, starRingEnd_self_apply]
    ring
  have hX : X = A + Complex.I • B := by
    ext i j
    simp only [A, B, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination ((1 / 2 : ℂ) * (X i j - (star X) i j)) * Complex.I_mul_I
  rw [hX, hsNorm_center_selfAdjoint_add_I_smul_sq hA hB,
    matrixCoordinateEnergy_selfAdjoint_add_I_smul U hA hB, mul_add]
  exact add_le_add
    (matrixCoordinateEnergy_full_cheeger_hermitian U hα hexpand hA.isHermitian)
    (matrixCoordinateEnergy_full_cheeger_hermitian U hα hexpand hB.isHermitian)

theorem matrixCoordinateEnergy_corner_cheeger {d h : ℕ} [NeZero d] [NeZero h]
    (U : Fin h → UnitaryMatrix d)
    {P : CMatrix d} (hP : IsStarProjection P) (hPne : P ≠ 0)
    (hred : ∀ j, Commute P (U j).val) {α : ℝ} (hα : 0 ≤ α)
    (hexpand : ∀ p : CMatrix d, IsStarProjection p → p ≤ P → 2 * p.rank ≤ P.rank →
      α * matrixTraceReal d p ≤ matrixCoordinateEnergy U p)
    (X : CMatrix d) (hleft : P * X = X) (hright : X * P = X) :
    α ^ 2 * hsNorm (X - (normalizedTrace X / normalizedTrace P) • P) ^ 2 ≤
      matrixCoordinateEnergy U X := by
  set r := P.rank
  have hr_pos : 0 < r := matrixProjection_rank_pos hP hPne
  haveI : NeZero r := ⟨hr_pos.ne'⟩
  -- Build an isometry frame F : Matrix (Fin d) (Fin r) ℂ with Fᴴ * F = 1, F * Fᴴ = P
  let e : MatrixProjectionRangeIndex hP ≃ Fin r :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_subtype, ← matrix_rank_eq_nonzero_eigenvalue_card hP.isSelfAdjoint.isHermitian])
  let F : Matrix (Fin d) (Fin r) ℂ :=
    Matrix.reindex (Equiv.refl (Fin d)) e (matrixProjectionFrame hP)
  have hFi : Fᴴ * F = 1 := by
    ext a b
    have h1 := congrFun (congrFun (matrixProjectionFrame_initial hP) (e.symm a)) (e.symm b)
    simpa [F, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply] using h1
  have hFf : F * Fᴴ = P := by
    ext a b
    have h1 := congrFun (congrFun (matrixProjectionFrame_final hP) a) b
    simp only [F, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.conjTranspose_apply, Equiv.refl_symm, Equiv.refl_apply]
    rw [e.symm.sum_comp (fun k => matrixProjectionFrame hP a k * star (matrixProjectionFrame hP b k))]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h1
  -- Reduced unitaries V j = Fᴴ * U j * F on CMatrix r
  have hVunit : ∀ j : Fin h, Fᴴ * (U j).val * F ∈ UnitaryMatrix r := fun j => by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hPF : P * F = F := by rw [← hFf, Matrix.mul_assoc, hFi, Matrix.mul_one]
    have hU1 : (U j).valᴴ * (U j).val = 1 := by simpa [Matrix.star_eq_conjTranspose] using (U j).prop.1
    calc (Fᴴ * (U j).val * F)ᴴ * (Fᴴ * (U j).val * F)
        = Fᴴ * ((U j).valᴴ * ((F * Fᴴ) * ((U j).val * F))) := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Fᴴ * ((U j).valᴴ * ((P * (U j).val) * F)) := by rw [hFf, Matrix.mul_assoc P]
      _ = Fᴴ * (((U j).valᴴ * (U j).val) * (P * F)) := by rw [(hred j).eq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU1, hPF, Matrix.one_mul, hFi]
  let V : Fin h → UnitaryMatrix r := fun j => ⟨Fᴴ * (U j).val * F, hVunit j⟩
  -- For any Y : CMatrix r, lifting scales energy and trace by r / d
  have hscale_comm : ∀ (j : Fin h) (Y : CMatrix r),
      (U j).val * matrixFrameLift F Y - matrixFrameLift F Y * (U j).val =
        matrixFrameLift F ((V j).val * Y - Y * (V j).val) := fun j Y => by
    have hPF : P * F = F := by rw [← hFf, Matrix.mul_assoc, hFi, Matrix.mul_one]
    have hFhP : Fᴴ * P = Fᴴ := by rw [← hFf, ← Matrix.mul_assoc, hFi, Matrix.one_mul]
    have hUF : P * ((U j).val * F) = (U j).val * F := by
      rw [← Matrix.mul_assoc, (hred j).eq, Matrix.mul_assoc, hPF]
    have hFhU : (Fᴴ * (U j).val) * P = Fᴴ * (U j).val := by
      rw [Matrix.mul_assoc, ← (hred j).eq, ← Matrix.mul_assoc, hFhP]
    simp only [matrixFrameLift, V, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have h1 : F * (Fᴴ * ((U j).val * (F * (Y * Fᴴ)))) = (U j).val * (F * (Y * Fᴴ)) := by
      calc F * (Fᴴ * ((U j).val * (F * (Y * Fᴴ))))
          = (F * Fᴴ) * ((U j).val * F) * (Y * Fᴴ) := by simp only [Matrix.mul_assoc]
        _ = P * ((U j).val * F) * (Y * Fᴴ) := by rw [hFf]
        _ = (U j).val * (F * (Y * Fᴴ)) := by rw [hUF]; simp only [Matrix.mul_assoc]
    have h2 : F * (Y * (Fᴴ * ((U j).val * (F * Fᴴ)))) = F * (Y * (Fᴴ * (U j).val)) := by
      rw [hFf, ← Matrix.mul_assoc Fᴴ (U j).val P, hFhU]
    rw [h1, h2]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hr_pos' : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hhs_scale : ∀ Z : CMatrix r,
      hsNorm (matrixFrameLift F Z) ^ 2 = ((r : ℝ) / (d : ℝ)) * hsNorm Z ^ 2 := fun Z => by
    rw [← rectHSNorm_eq_hsNorm, matrixFrameLift_hsNorm d hFi Z, ← rectHSNorm_eq_hsNorm]
    rw [← matrixTraceReal_gram, ← matrixTraceReal_gram, matrixTraceReal, matrixTraceReal]
    field_simp
  have henergy_scale : ∀ Y : CMatrix r,
      matrixCoordinateEnergy U (matrixFrameLift F Y) =
        ((r : ℝ) / (d : ℝ)) * matrixCoordinateEnergy V Y := fun Y => by
    simp only [matrixCoordinateEnergy, hscale_comm, hhs_scale, ← Finset.mul_sum]; ring
  -- Verify expansion on CMatrix r
  have hexpand_r : ∀ q : CMatrix r, IsStarProjection q → 2 * q.rank ≤ r →
      α * matrixTraceReal r q ≤ matrixCoordinateEnergy V q := by
    intro q hq hqrank
    have hLq : IsStarProjection (matrixFrameLift F q) := by
      refine ⟨?_, ?_⟩
      · show matrixFrameLift F q * matrixFrameLift F q = matrixFrameLift F q
        rw [matrixFrameLift_mul hFi, hq.isIdempotentElem.eq]
      · show star (matrixFrameLift F q) = matrixFrameLift F q
        rw [Matrix.star_eq_conjTranspose, matrixFrameLift_star, ← Matrix.star_eq_conjTranspose,
          hq.isSelfAdjoint.star_eq]
    have hLqP : matrixFrameLift F q ≤ P := by
      rw [← hFf, ← matrixFrameLift_one F]
      have hps := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hq.le_one)).mul_mul_conjTranspose_same F
      apply sub_nonneg.mp
      rw [← matrixFrameLift_sub]; exact hps.nonneg
    have hLqrank : (matrixFrameLift F q).rank = q.rank := by
      have h1 := matrixTraceReal_projection_rank 1 hLq
      have h2 := matrixTraceReal_projection_rank 1 hq
      rw [matrixFrameLift_trace 1 hFi] at h1
      simp only [Nat.cast_one, div_one] at h1 h2
      exact_mod_cast h1.symm.trans h2
    have hE := hexpand (matrixFrameLift F q) hLq hLqP (by rwa [hLqrank])
    rw [henergy_scale, matrixFrameLift_trace d hFi] at hE
    have htr_scale : matrixTraceReal d q = ((r : ℝ) / (d : ℝ)) * matrixTraceReal r q := by
      simp only [matrixTraceReal]; field_simp
    rw [htr_scale] at hE
    have hratio : 0 < (r : ℝ) / (d : ℝ) := div_pos hr_pos' hd_pos
    nlinarith
  -- Apply full Cheeger to Y = Fᴴ * X * F
  let Y : CMatrix r := Fᴴ * X * F
  have hLY : matrixFrameLift F Y = X := by
    rw [matrixFrameLift_compression, hFf, hleft, hright]
  have htr_ratio : normalizedTrace X / normalizedTrace P = normalizedTrace Y := by
    have htrX : Matrix.trace X = Matrix.trace Y := by
      rw [← hLY, matrixFrameLift, Matrix.trace_mul_cycle, hFi, Matrix.one_mul]
    have htrP : Matrix.trace P = (r : ℂ) := by
      rw [← hFf, Matrix.trace_mul_comm, hFi, Matrix.trace_one, Fintype.card_fin]
    simp only [normalizedTrace, htrX, htrP]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
    field_simp
  have hcenter : X - (normalizedTrace X / normalizedTrace P) • P =
      matrixFrameLift F (Y - normalizedTrace Y • 1) := by
    rw [matrixFrameLift_sub, matrixFrameLift_smul, matrixFrameLift_one, hFf, hLY, htr_ratio]
  have hcheeg := matrixCoordinateEnergy_full_cheeger V hα hexpand_r Y
  rw [hcenter, hhs_scale, ← hLY, henergy_scale]
  have hratio : 0 ≤ (r : ℝ) / (d : ℝ) := div_nonneg hr_pos'.le hd_pos.le
  nlinarith

end DiscreteCheeger

/-! ## 3. Scalar-Gap Partition, Refinement, & Nonzero Filtering -/

section ScalarGapPartition

variable {d h : ℕ}

structure MatrixScalarGapPartition (U : Fin h → UnitaryMatrix d) (c : ℝ) where
  n : ℕ
  E : Fin n → CMatrix d
  projection : ∀ i, IsStarProjection (E i)
  orthogonal : Pairwise (fun i j => E i * E j = 0)
  sum_one : ∑ i, E i = 1
  reducing : ∀ i j, Commute (E i) (U j).val
  scalar_gap : ∀ i, E i ≠ 0 → ∀ X : CMatrix d, E i * X = X → X * E i = X →
    c * hsNorm (X - (normalizedTrace X / normalizedTrace (E i)) • E i) ^ 2 ≤
      matrixCoordinateEnergy U X

theorem normalizedTrace_projection_ne_zero [NeZero d] {P : CMatrix d}
    (hP : IsStarProjection P) (hne : P ≠ 0) : normalizedTrace P ≠ 0 := fun hz => by
  have hre : (normalizedTrace P).re = 0 := by rw [hz, Complex.zero_re]
  have hpos := matrixProjection_trace_re_pos hP hne
  linarith

private theorem matrixRankOneCorner_scalar [NeZero d] {P : CMatrix d}
    (hP : IsStarProjection P) (hrank : P.rank = 1) (X : CMatrix d)
    (hleft : P * X = X) (hright : X * P = X) :
    X = (normalizedTrace X / normalizedTrace P) • P := by
  let e : MatrixProjectionRangeIndex hP ≃ Fin 1 :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_subtype, ← matrix_rank_eq_nonzero_eigenvalue_card hP.isSelfAdjoint.isHermitian, hrank])
  let F : Matrix (Fin d) (Fin 1) ℂ := Matrix.reindex (Equiv.refl (Fin d)) e (matrixProjectionFrame hP)
  have hFi : Fᴴ * F = 1 := by
    ext a b
    have h1 := congrFun (congrFun (matrixProjectionFrame_initial hP) (e.symm a)) (e.symm b)
    simpa [F, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply] using h1
  have hFf : F * Fᴴ = P := by
    ext a b
    have h1 := congrFun (congrFun (matrixProjectionFrame_final hP) a) b
    simp only [F, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.conjTranspose_apply, Equiv.refl_symm, Equiv.refl_apply]
    rw [e.symm.sum_comp (fun k => matrixProjectionFrame hP a k * star (matrixProjectionFrame hP b k))]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h1
  let c : ℂ := (Fᴴ * X * F) 0 0
  have hY : Fᴴ * X * F = c • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext a b
    rw [Fin.eq_zero a, Fin.eq_zero b]
    simp [c]
  have hXc : X = c • P := by
    calc X = P * X * P := by rw [hleft, hright]
      _ = F * (Fᴴ * X * F) * Fᴴ := by rw [← hFf]; simp only [Matrix.mul_assoc]
      _ = c • P := by rw [hY, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hFf]
  have hPne : P ≠ 0 := fun hz => by subst hz; simp [Matrix.rank_zero] at hrank
  have htrP : normalizedTrace P ≠ 0 := normalizedTrace_projection_ne_zero hP hPne
  have htrX : normalizedTrace X = c * normalizedTrace P := by rw [hXc, normalizedTrace_smul]
  rw [htrX, mul_div_cancel_right₀ c htrP, hXc]

theorem exists_matrixScalarGapPartition_refinement [NeZero d] {n : ℕ}
    (U : Fin h → UnitaryMatrix d) (c : ℝ) (P : Option (Fin n) → CMatrix d)
    (hP : ∀ i, IsStarProjection (P i)) (horth : Pairwise (fun i j => P i * P j = 0))
    (hsum : ∑ i, P i = 1) (hred : ∀ i j, Commute (P i) (U j).val)
    (hbad : ∀ j, P none * (U j).val = P none)
    (hgap : ∀ i, P (some i) ≠ 0 → ∀ X : CMatrix d,
      P (some i) * X = X → X * P (some i) = X →
        c * hsNorm (X - (normalizedTrace X / normalizedTrace (P (some i))) • P (some i)) ^ 2 ≤
          matrixCoordinateEnergy U X) :
    ∃ Q : MatrixScalarGapPartition U c, Q.n = n + d := by
  have hPn := hP none
  set H := hPn.isSelfAdjoint.isHermitian
  let piece : Fin d → CMatrix d := fun k =>
    if H.eigenvalues k = 0 then 0 else matrixBasisProjection H.eigenvectorUnitary {k}
  have hpiece_proj : ∀ k, IsStarProjection (piece k) := fun k => by
    dsimp only [piece]; split_ifs
    · exact IsStarProjection.zero _
    · exact matrixBasisProjection_isStarProjection _ _
  have hpiece_orth : Pairwise (fun k l => piece k * piece l = 0) := by
    intro k l hkl
    dsimp only [piece]; split_ifs with hk hl
    · simp
    · simp
    · simp
    · rw [matrixBasisProjection, matrixBasisProjection]
      set Dk := Matrix.diagonal (fun a : Fin d => if a ∈ ({k} : Finset (Fin d)) then (1 : ℂ) else 0)
      set Dl := Matrix.diagonal (fun a : Fin d => if a ∈ ({l} : Finset (Fin d)) then (1 : ℂ) else 0)
      have hdiag : Dk * Dl = 0 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext a b
        by_cases hak : a = k
        · subst hak; simp [Matrix.diagonal_apply, hkl]
        · simp [Matrix.diagonal_apply, hak]
      calc (H.eigenvectorUnitary.val * Dk * star H.eigenvectorUnitary.val) *
          (H.eigenvectorUnitary.val * Dl * star H.eigenvectorUnitary.val)
          = H.eigenvectorUnitary.val * (Dk * ((star H.eigenvectorUnitary.val *
              H.eigenvectorUnitary.val) * Dl)) * star H.eigenvectorUnitary.val := by
              simp only [Matrix.mul_assoc]
        _ = H.eigenvectorUnitary.val * (Dk * Dl) * star H.eigenvectorUnitary.val := by
              rw [H.eigenvectorUnitary.prop.1, Matrix.one_mul]
        _ = 0 := by rw [hdiag, Matrix.mul_zero, Matrix.zero_mul]
  have hpiece_sum : ∑ k : Fin d, piece k = P none := by
    have hspec : P none = H.eigenvectorUnitary.val *
        Matrix.diagonal (fun k => (H.eigenvalues k : ℂ)) * star H.eigenvectorUnitary.val := by
      simpa [H, Unitary.conjStarAlgAut_apply] using H.spectral_theorem
    have hdiag_sum : Matrix.diagonal (fun k : Fin d => (H.eigenvalues k : ℂ)) =
        ∑ k : Fin d, if H.eigenvalues k = 0 then (0 : CMatrix d) else
          Matrix.diagonal (fun a : Fin d => if a ∈ ({k} : Finset (Fin d)) then (1 : ℂ) else 0) := by
      ext a b
      rw [Matrix.sum_apply, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab
        rw [if_pos rfl, Finset.sum_eq_single a]
        · rcases matrixProjection_eigenvalues_mem hPn a with h0 | h1
          · simp [h0]
          · simp [h1]
        · intro k _ hka; split_ifs <;> simp [hka.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      · rw [if_neg hab]
        refine (Finset.sum_eq_zero fun k _ => ?_).symm
        split_ifs <;> simp [hab]
    rw [hspec, hdiag_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [piece]; split_ifs <;> simp [matrixBasisProjection]
  have hpiece_le : ∀ k, piece k ≤ P none := fun k => by
    rw [← hpiece_sum]
    have hrem : ∑ l ∈ Finset.univ.erase k, piece l ≥ 0 :=
      Finset.sum_nonneg fun l _ => (hpiece_proj l).nonneg
    have hsplit : ∑ l : Fin d, piece l = piece k + ∑ l ∈ Finset.univ.erase k, piece l :=
      (Finset.add_sum_erase Finset.univ piece (Finset.mem_univ k)).symm
    rw [hsplit]; exact le_add_of_nonneg_right hrem
  have hpiece_comm : ∀ k j, Commute (piece k) (U j).val := fun k j => by
    have hmul : piece k * P none = piece k := (projection_le_iff_mul_eq_left (hpiece_proj k) hPn).mp (hpiece_le k)
    have hmulR : P none * piece k = piece k := (projection_le_iff_mul_eq_right (hpiece_proj k) hPn).mp (hpiece_le k)
    have hUbad : (U j).val * P none = P none := by rw [← (hred none j).eq, hbad j]
    show piece k * (U j).val = (U j).val * piece k
    calc piece k * (U j).val = piece k * (P none * (U j).val) := by rw [← Matrix.mul_assoc, hmul]
      _ = piece k * P none := by rw [hbad j]
      _ = P none * piece k := by rw [hmul, hmulR]
      _ = (U j).val * (P none * piece k) := by rw [← Matrix.mul_assoc, hUbad]
      _ = (U j).val * piece k := by rw [hmulR]
  let E : Fin (n + d) → CMatrix d := Fin.addCases (fun i => P (some i)) piece
  have hE_proj : ∀ i, IsStarProjection (E i) := fun i =>
    Fin.addCases (motive := fun i => IsStarProjection (E i))
      (fun i' => by simpa [E] using hP (some i')) (fun k' => by simpa [E] using hpiece_proj k') i
  have hE_orth : Pairwise (fun i j => E i * E j = 0) := by
    intro i j hij
    refine Fin.addCases (motive := fun i => i ≠ j → E i * E j = 0) (fun i' => ?_) (fun k' => ?_) i hij
    · refine Fin.addCases (motive := fun j => Fin.castAdd d i' ≠ j → E (Fin.castAdd d i') * E j = 0)
        (fun j' hne => ?_) (fun l' _ => ?_) j
      · have hne' : (some i' : Option (Fin n)) ≠ some j' := fun h =>
          hne (congrArg (Fin.castAdd d) (Option.some.inj h))
        simpa [E] using horth hne'
      · have hle := (projection_le_iff_mul_eq_right (hpiece_proj l') hPn).mp (hpiece_le l')
        have hor := horth (show (some i' : Option (Fin n)) ≠ none from Option.some_ne_none _)
        simp only [E, Fin.addCases_left, Fin.addCases_right]
        rw [← hle, ← Matrix.mul_assoc, hor, Matrix.zero_mul]
    · refine Fin.addCases (motive := fun j => Fin.natAdd n k' ≠ j → E (Fin.natAdd n k') * E j = 0)
        (fun j' _ => ?_) (fun l' hne => ?_) j
      · have hle := (projection_le_iff_mul_eq_left (hpiece_proj k') hPn).mp (hpiece_le k')
        have hor := horth (show (none : Option (Fin n)) ≠ some j' from (Option.some_ne_none _).symm)
        simp only [E, Fin.addCases_left, Fin.addCases_right]
        rw [← hle, Matrix.mul_assoc, hor, Matrix.mul_zero]
      · have hne' : k' ≠ l' := fun h => hne (congrArg (Fin.natAdd n) h)
        simpa [E] using hpiece_orth hne'
  have hE_sum : ∑ i : Fin (n + d), E i = 1 := by
    rw [Fin.sum_univ_add]
    simp only [E, Fin.addCases_left, Fin.addCases_right, hpiece_sum]
    simpa [Fintype.sum_option, add_comm] using hsum
  have hE_red : ∀ i j, Commute (E i) (U j).val := fun i j =>
    Fin.addCases (motive := fun i => Commute (E i) (U j).val)
      (fun i' => by simpa [E] using hred (some i') j)
      (fun k' => by simpa [E] using hpiece_comm k' j) i
  have hE_gap : ∀ i, E i ≠ 0 → ∀ X : CMatrix d, E i * X = X → X * E i = X →
      c * hsNorm (X - (normalizedTrace X / normalizedTrace (E i)) • E i) ^ 2 ≤
        matrixCoordinateEnergy U X := by
    intro i
    refine Fin.addCases (motive := fun i => E i ≠ 0 → ∀ X : CMatrix d, E i * X = X → X * E i = X →
      c * hsNorm (X - (normalizedTrace X / normalizedTrace (E i)) • E i) ^ 2 ≤
        matrixCoordinateEnergy U X) (fun i' => ?_) (fun k' => ?_) i
    · simpa [E] using hgap i'
    · intro hne X hl hr
      simp only [E, Fin.addCases_right] at hne hl hr ⊢
      have hrank : (piece k').rank = 1 := by
        dsimp only [piece] at hne ⊢
        split_ifs with h0
        · rw [if_pos h0] at hne; exact absurd rfl hne
        · rw [matrixBasisProjection_rank, Finset.card_singleton]
      have hsc := matrixRankOneCorner_scalar (hpiece_proj k') hrank X hl hr
      rw [← hsc, sub_self, hsNorm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact matrixCoordinateEnergy_nonneg U X
  exact ⟨⟨n + d, E, hE_proj, hE_orth, hE_sum, hE_red, hE_gap⟩, rfl⟩

theorem MatrixScalarGapPartition.exists_nonzero {U : Fin h → UnitaryMatrix d} {c : ℝ}
    (P : MatrixScalarGapPartition U c) :
    ∃ Q : MatrixScalarGapPartition U c, (∀ i, Q.E i ≠ 0) ∧ Q.n ≤ d ∧
      (∀ i, ∃ j, Q.E i = P.E j) := by
  classical
  let S : Finset (Fin P.n) := Finset.univ.filter (fun j => P.E j ≠ 0)
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let E' : Fin S.card → CMatrix d := fun i => P.E (e i).val
  have hproj : ∀ i, IsStarProjection (E' i) := fun i => P.projection (e i).val
  have horth : Pairwise (fun i j => E' i * E' j = 0) := fun i j hij =>
    P.orthogonal (fun h => hij (e.injective (Subtype.ext h)))
  have hsum : ∑ i : Fin S.card, E' i = 1 := by
    rw [e.sum_comp (fun x : S => P.E x.val), Finset.sum_coe_sort S P.E]
    have hfilt : ∑ j ∈ S, P.E j = ∑ j : Fin P.n, P.E j := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    rw [hfilt, P.sum_one]
  have hne : ∀ i, E' i ≠ 0 := fun i => (Finset.mem_filter.mp (e i).prop).2
  have hlen : S.card ≤ d := by
    have h1 : S.card = ∑ _i : Fin S.card, 1 := by simp
    have h2 : ∑ _i : Fin S.card, 1 ≤ ∑ i : Fin S.card, (E' i).rank :=
      Finset.sum_le_sum fun i _ => matrixProjection_rank_pos (hproj i) (hne i)
    have h3 : ∑ i : Fin S.card, (E' i).rank = d := by
      have htr := congrArg (matrixTraceReal 1) hsum
      rw [matrixTraceReal_sum, matrixTraceReal, Matrix.trace_one, Fintype.card_fin,
        Complex.natCast_re, Nat.cast_one, div_one] at htr
      simp_rw [matrixTraceReal_projection_rank 1 (hproj _), Nat.cast_one, div_one] at htr
      exact_mod_cast htr
    omega
  exact ⟨⟨S.card, E', hproj, horth, hsum, fun i j => P.reducing (e i).val j,
    fun i => P.scalar_gap (e i).val⟩, hne, hlen, fun i => ⟨(e i).val, rfl⟩⟩

end ScalarGapPartition

/-! ## 4. Partition Scalar Algebra & Markov Bimodule -/

section PartitionAlgebraAndBimodule

variable {d h : ℕ} {μ : Type*} [Fintype μ]

noncomputable def matrixPartitionScalarSum (E : μ → CMatrix d) (c : μ → ℂ) : CMatrix d :=
  ∑ i, c i • E i

def matrixPartitionScalarAlgebra (E : μ → CMatrix d) : StarSubalgebra ℂ (CMatrix d) :=
  StarAlgebra.adjoin ℂ (Set.range E)

omit [Fintype μ] in
theorem matrixPartitionScalarAlgebra_projection_mem (E : μ → CMatrix d) (i : μ) :
    E i ∈ matrixPartitionScalarAlgebra E :=
  StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩

theorem matrixLazyMarkov_pow_bimodule (U : Fin h → UnitaryMatrix d) (n : ℕ) (A X B : CMatrix d)
    (hA : ∀ j, Commute (U j).val A) (hB : ∀ j, Commute (U j).val B) :
    (matrixLazyMarkov U ^ n) (A * X * B) = A * (matrixLazyMarkov U ^ n) X * B := by
  have hconj : ∀ (V : UnitaryMatrix d) (Y : CMatrix d),
      Commute V.val A → Commute V.val B →
      matrixUnitaryConjugation V (A * Y * B) = A * matrixUnitaryConjugation V Y * B := fun V Y hAV hBV => by
    rw [matrixUnitaryConjugation_mul, matrixUnitaryConjugation_mul]
    have h1 : matrixUnitaryConjugation V A = A := (commute_unitary_iff_star_right_conjugate V.prop).mp hAV
    have h2 : matrixUnitaryConjugation V B = B := (commute_unitary_iff_star_right_conjugate V.prop).mp hBV
    rw [h1, h2]
  have hinv : ∀ (V : UnitaryMatrix d) {Z : CMatrix d}, Commute V.val Z → Commute (V⁻¹).val Z := fun V Z hVZ => by
    apply (commute_unitary_iff_star_right_conjugate (V⁻¹).prop).mpr
    simpa only [Matrix.UnitaryGroup.inv_val, star_star] using
      (commute_unitary_iff_star_left_conjugate V.prop).mp hVZ
  have hstep : ∀ Y, matrixLazyMarkov U (A * Y * B) = A * matrixLazyMarkov U Y * B := fun Y => by
    simp only [matrixLazyMarkov_apply, fun j => hconj (U j) Y (hA j) (hB j),
      fun j => hconj (U j)⁻¹ Y (hinv (U j) (hA j)) (hinv (U j) (hB j)),
      mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, hstep, Module.End.mul_apply]

theorem matrixLazyMarkov_pow_pairing [NeZero d] (U : Fin h → UnitaryMatrix d) (n : ℕ)
    (X Y : CMatrix d) :
    normalizedTrace (star ((matrixLazyMarkov U ^ n) X) * Y) =
      normalizedTrace (star X * (matrixLazyMarkov U ^ n) Y) := by
  induction n generalizing X Y with
  | zero => rfl
  | succ n ih =>
    calc normalizedTrace (star ((matrixLazyMarkov U ^ (n + 1)) X) * Y)
        = normalizedTrace (star (matrixLazyMarkov U ((matrixLazyMarkov U ^ n) X)) * Y) := by
          rw [pow_succ', Module.End.mul_apply]
      _ = normalizedTrace (star ((matrixLazyMarkov U ^ n) X) * matrixLazyMarkov U Y) :=
          matrixLazyMarkov_pairing U _ Y
      _ = normalizedTrace (star X * (matrixLazyMarkov U ^ n) (matrixLazyMarkov U Y)) := ih X _
      _ = normalizedTrace (star X * (matrixLazyMarkov U ^ (n + 1)) Y) := by
          rw [pow_succ, Module.End.mul_apply]

theorem MatrixScalarGapPartition.markov_pow_bimodule {U : Fin h → UnitaryMatrix d} {c : ℝ}
    (Q : MatrixScalarGapPartition U c) (n : ℕ) (A X B : CMatrix d)
    (hA : A ∈ matrixPartitionScalarAlgebra Q.E) (hB : B ∈ matrixPartitionScalarAlgebra Q.E) :
    (matrixLazyMarkov U ^ n) (A * X * B) = A * (matrixLazyMarkov U ^ n) X * B := by
  have hcomm : ∀ Z ∈ matrixPartitionScalarAlgebra Q.E, ∀ j : Fin h, Commute (U j).val Z := by
    intro Z hZ j
    let C : StarSubalgebra ℂ (CMatrix d) := {
      carrier := {W | Commute (U j).val W}
      mul_mem' := fun ha hb => Commute.mul_right ha hb
      one_mem' := Commute.one_right _
      add_mem' := fun ha hb => Commute.add_right ha hb
      zero_mem' := Commute.zero_right _
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Commute.smul_right (Commute.one_right _) r
      star_mem' := fun {W} hW => by
        have hUinv : Commute (U j).valᴴ W := by
          have := (commute_unitary_iff_star_left_conjugate (U j).prop).mp hW
          have h1 := (commute_unitary_iff_star_right_conjugate (U j)⁻¹.prop).mpr
            (by simpa [Matrix.UnitaryGroup.inv_val, star_star] using this)
          simpa [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose] using h1
        have := congrArg Matrix.conjTranspose hUinv.eq
        simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.star_eq_conjTranspose] using this.symm }
    have hle : matrixPartitionScalarAlgebra Q.E ≤ C :=
      StarAlgebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact (Q.reducing i j).symm)
    exact hle hZ
  exact matrixLazyMarkov_pow_bimodule U n A X B (hcomm A hA) (hcomm B hB)

end PartitionAlgebraAndBimodule

/-! ## 5. Corner Markov Decay & Scalar Mixing Error -/

section CornerMixing

variable {d h : ℕ} [NeZero d]

def matrixCornerSubmodule (P : CMatrix d) : Submodule ℂ (CMatrix d) where
  carrier := {X | P * X = X ∧ X * P = X}
  zero_mem' := ⟨mul_zero P, zero_mul P⟩
  add_mem' := fun hX hY => ⟨by rw [mul_add, hX.1, hY.1], by rw [add_mul, hX.2, hY.2]⟩
  smul_mem' := fun c _ hX => ⟨by rw [mul_smul_comm, hX.1], by rw [smul_mul_assoc, hX.2]⟩

def matrixCornerHilbert (P : CMatrix d) : Submodule ℂ (FiniteMatrixHilbert d) :=
  (matrixCornerSubmodule P).map (finiteMatrixHilbertEquiv d).toLinearMap

noncomputable def matrixCornerTraceScalar (P : CMatrix d) : CMatrix d →ₗ[ℂ] CMatrix d where
  toFun X := (normalizedTrace X / normalizedTrace P) • P
  map_add' X Y := by rw [normalizedTrace_add, add_div, add_smul]
  map_smul' c X := by
    change (normalizedTrace (c • X) / normalizedTrace P) • P = c • ((normalizedTrace X / normalizedTrace P) • P)
    rw [normalizedTrace_smul, mul_div_assoc, smul_smul]

noncomputable def matrixCornerMapError (F : CMatrix d →ₗ[ℂ] CMatrix d) (P : CMatrix d) :
    matrixCornerHilbert P →L[ℂ] FiniteMatrixHilbert d :=
  (matrixMapHilbert (F - matrixCornerTraceScalar P)).comp (matrixCornerHilbert P).subtypeL

noncomputable def matrixCornerMarkovError (U : Fin h → UnitaryMatrix d) (P : CMatrix d) (n : ℕ) :
    matrixCornerHilbert P →L[ℂ] FiniteMatrixHilbert d :=
  matrixCornerMapError (matrixLazyMarkov U ^ n) P

noncomputable def matrixScalarCornerError {U : Fin h → UnitaryMatrix d} {c : ℝ}
    (Q : MatrixScalarGapPartition U c) (n : ℕ) : ℝ :=
  ↑(Finset.univ.sup (fun i : Fin Q.n => ‖matrixCornerMarkovError U (Q.E i) n‖₊))

noncomputable def matrixScalarMixingError {μ : Type*} [Fintype μ]
    (E : μ → CMatrix d) (F : CMatrix d →ₗ[ℂ] CMatrix d) : ℝ :=
  ↑(Finset.univ.sup (fun i => ‖matrixCornerMapError F (E i)‖₊))

theorem matrixScalarMixingError_nonneg {μ : Type*} [Fintype μ]
    (E : μ → CMatrix d) (F : CMatrix d →ₗ[ℂ] CMatrix d) :
    0 ≤ matrixScalarMixingError E F := NNReal.coe_nonneg _

theorem matrixScalarMixingError_hsNorm_le {μ : Type*} [Fintype μ]
    (E : μ → CMatrix d) (F : CMatrix d →ₗ[ℂ] CMatrix d)
    (i : μ) (X : CMatrix d) (hleft : E i * X = X) (hright : X * E i = X) :
    hsNorm (F X - (normalizedTrace X / normalizedTrace (E i)) • E i) ≤
      matrixScalarMixingError E F * hsNorm X := by
  let ξ : matrixCornerHilbert (E i) := ⟨finiteMatrixHilbertEquiv d X, ⟨X, ⟨hleft, hright⟩, rfl⟩⟩
  have hn := (matrixCornerMapError F (E i)).le_opNorm ξ
  have hnorm : ‖ξ‖ = hsNorm X := finiteMatrixHilbert_norm d X
  have hsup : ‖matrixCornerMapError F (E i)‖ ≤ matrixScalarMixingError E F := by
    exact_mod_cast Finset.le_sup (f := fun j => ‖matrixCornerMapError F (E j)‖₊) (Finset.mem_univ i)
  change hsNorm (F X - (normalizedTrace X / normalizedTrace (E i)) • E i) ≤ _
  have hL : ‖matrixCornerMapError F (E i) ξ‖ =
      hsNorm (F X - (normalizedTrace X / normalizedTrace (E i)) • E i) := by
    simpa [matrixCornerMapError, matrixCornerTraceScalar, ξ] using
      finiteMatrixHilbert_norm d (F X - (normalizedTrace X / normalizedTrace (E i)) • E i)
  rw [hL, hnorm] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right hsup (hsNorm_nonneg X))

/-- Positive self-adjoint operator bound on an invariant Hilbert subspace:
if `0 ≤ T` and `Re ⟨x, T x⟩ ≤ r ‖x‖²` for all `x ∈ S` with `T(S) ⊆ S`, then `‖T^n x‖ ≤ r^n ‖x‖`. -/
private theorem positive_invariant_pow_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (S : Submodule ℂ H) [CompleteSpace S]
    (hinv : ∀ x ∈ S, T x ∈ S) (hT0 : 0 ≤ T) {r : ℝ} (hr : 0 ≤ r)
    (hform : ∀ x ∈ S, (inner ℂ x (T x)).re ≤ r * ‖x‖ ^ 2) (n : ℕ) (x : H) (hx : x ∈ S) :
    ‖(T ^ n) x‖ ≤ r ^ n * ‖x‖ := by
  -- Define the restricted operator T_S : S →L[ℂ] S
  let TS : S →L[ℂ] S := ContinuousLinearMap.codRestrict (T.comp S.subtypeL) S (fun y => hinv y.val y.prop)
  have hTsa : IsSelfAdjoint T := hT0.isSelfAdjoint
  have hTS_sym : ∀ y z : S, inner ℂ (TS y) z = inner ℂ y (TS z) := fun y z => by
    change inner ℂ (T y.val) z.val = inner ℂ y.val (T z.val)
    have h1 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hTsa
    exact h1 y.val z.val
  have hTS_nonneg : ∀ y : S, 0 ≤ (inner ℂ y (TS y)).re := fun y => by
    change 0 ≤ (inner ℂ y.val (T y.val)).re
    simpa only [ContinuousLinearMap.zero_apply, inner_zero_right, Complex.zero_re] using
      operator_re_inner_mono hT0 y.val
  have hTS_norm : ‖TS‖ ≤ r := by
    -- For symmetric TS with 0 ≤ ⟨y, TS y⟩ ≤ r ‖y‖², Cauchy-Schwarz for positive form gives
    -- ‖TS y‖² = ⟨TS y, TS y⟩ ≤ r ⟨y, TS y⟩ ≤ r² ‖y‖²!
    -- Even simpler: Re ⟨y, TS y⟩ ∈ [0, r ‖y‖²] ⇒ ‖TS‖ ≤ r via polarization!
    refine ContinuousLinearMap.opNorm_le_bound TS hr fun y => ?_
    -- Standard trick: for any t > 0 and z = TS y, 0 ≤ Re ⟨t y - z, TS (t y - z)⟩
    -- and 0 ≤ Re ⟨t y + z, (r I - TS) (t y + z)⟩? Even simpler:
    -- Let z = TS y. Expand 0 ≤ Re ⟨z, (r • 1 - TS) z⟩? No, we need ‖TS y‖ ≤ r ‖y‖!
    -- Expand 0 ≤ Re ⟨r • y - TS y, (r • 1 - TS) ...⟩ — use the 2-line Cauchy-Schwarz for positive form
    -- B(u, v) = ⟨u, TS v⟩: |⟨u, TS v⟩|² ≤ ⟨u, TS u⟩ ⟨v, TS v⟩!
    -- Take u = TS y, v = y: ‖TS y‖⁴ = |⟨TS y, TS y⟩|² ≤ ⟨TS y, TS (TS y)⟩ ⟨y, TS y⟩
    -- ≤ (r ‖TS y‖²) * (r ‖y‖²) = r² ‖TS y‖² ‖y‖² ⇒ ‖TS y‖ ≤ r ‖y‖!
    have hB_cs : ∀ u v : S, (inner ℂ u (TS v)).re ^ 2 ≤
        (inner ℂ u (TS u)).re * (inner ℂ v (TS v)).re := by
      intro u v
      have hquad : ∀ t : ℝ, 0 ≤ (inner ℂ (u + (t : ℂ) • v) (TS (u + (t : ℂ) • v))).re :=
        fun t => hTS_nonneg _
      have hexp : ∀ t : ℝ, (inner ℂ (u + (t : ℂ) • v) (TS (u + (t : ℂ) • v))).re =
          (inner ℂ u (TS u)).re + 2 * t * (inner ℂ u (TS v)).re + t ^ 2 * (inner ℂ v (TS v)).re := by
        intro t
        have hsym : (inner ℂ v (TS u)).re = (inner ℂ u (TS v)).re := by
          rw [← hTS_sym, ← inner_conj_symm, Complex.conj_re]
        simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, Complex.conj_ofReal, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsym]
        ring
      have hdisc : ∀ t : ℝ, 0 ≤ (inner ℂ v (TS v)).re * t ^ 2 +
          (2 * (inner ℂ u (TS v)).re) * t + (inner ℂ u (TS u)).re := fun t => by
        linarith [hquad t, hexp t]
      by_cases hv : (inner ℂ v (TS v)).re = 0
      · have hlin : ∀ t : ℝ, 0 ≤ 2 * (inner ℂ u (TS v)).re * t + (inner ℂ u (TS u)).re := fun t => by
          have := hdisc t; rw [hv, zero_mul, zero_add] at this; exact this
        have h0 : (inner ℂ u (TS v)).re = 0 := by
          by_contra hne
          have := hlin (-( (inner ℂ u (TS u)).re + 1) / (2 * (inner ℂ u (TS v)).re))
          have hcancel : 2 * (inner ℂ u (TS v)).re *
              (-((inner ℂ u (TS u)).re + 1) / (2 * (inner ℂ u (TS v)).re)) =
              -((inner ℂ u (TS u)).re + 1) := by field_simp
          linarith
        change (inner ℂ u (TS v)).re ^ 2 ≤ (inner ℂ u (TS u)).re * (inner ℂ v (TS v)).re
        rw [h0, hv]; simp
      · have hvpos : 0 < (inner ℂ v (TS v)).re := lt_of_le_of_ne (hTS_nonneg v) (Ne.symm hv)
        have hmin := hdisc (-(inner ℂ u (TS v)).re / (inner ℂ v (TS v)).re)
        have hsimp : (inner ℂ v (TS v)).re * (-(inner ℂ u (TS v)).re / (inner ℂ v (TS v)).re) ^ 2 +
            2 * (inner ℂ u (TS v)).re * (-(inner ℂ u (TS v)).re / (inner ℂ v (TS v)).re) +
            (inner ℂ u (TS u)).re =
            (inner ℂ u (TS u)).re - (inner ℂ u (TS v)).re ^ 2 / (inner ℂ v (TS v)).re := by
          field_simp; ring
        rw [hsimp] at hmin
        have := (div_le_iff₀ hvpos).mp (by linarith : (inner ℂ u (TS v)).re ^ 2 / (inner ℂ v (TS v)).re ≤ (inner ℂ u (TS u)).re)
        linarith
    have hstep := hB_cs (TS y) y
    have hL : (inner ℂ (TS y) (TS y)).re = ‖TS y‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    have hU1 : (inner ℂ (TS y) (TS (TS y))).re ≤ r * ‖TS y‖ ^ 2 := hform (TS y).val (TS y).prop
    have hU2 : (inner ℂ y (TS y)).re ≤ r * ‖y‖ ^ 2 := hform y.val y.prop
    rw [hL] at hstep
    have h4 : (‖TS y‖ ^ 2) ^ 2 ≤ (r * ‖TS y‖ ^ 2) * (r * ‖y‖ ^ 2) :=
      hstep.trans (mul_le_mul hU1 hU2 (hTS_nonneg y) (mul_nonneg hr (sq_nonneg _)))
    by_cases hz : ‖TS y‖ = 0
    · rw [hz]; exact mul_nonneg hr (norm_nonneg y)
    · have hzpos : 0 < ‖TS y‖ ^ 2 := sq_pos_of_ne_zero hz
      have hsq : ‖TS y‖ ^ 2 ≤ (r * ‖y‖) ^ 2 := by nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp hsq
  have hpow : ∀ k : ℕ, ((TS ^ k) ⟨x, hx⟩).val = (T ^ k) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
      change T ((TS ^ k) ⟨x, hx⟩).val = T ((T ^ k) x)
      rw [ih]
  have hpow_norm : ∀ k : ℕ, ‖TS ^ k‖ ≤ r ^ k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by simp)
    | succ k ih =>
      rw [pow_succ', pow_succ']
      exact (ContinuousLinearMap.opNorm_comp_le TS (TS ^ k)).trans
        (mul_le_mul hTS_norm ih (norm_nonneg _) hr)
  rw [← hpow n]
  calc ‖((TS ^ n) ⟨x, hx⟩).val‖ = ‖(TS ^ n) ⟨x, hx⟩‖ := rfl
    _ ≤ ‖TS ^ n‖ * ‖(⟨x, hx⟩ : S)‖ := (TS ^ n).le_opNorm _
    _ ≤ r ^ n * ‖x‖ := mul_le_mul_of_nonneg_right (hpow_norm n) (norm_nonneg x)

theorem MatrixScalarGapPartition.scalarCornerError_le [NeZero h]
    {U : Fin h → UnitaryMatrix d} {c : ℝ}
    (Q : MatrixScalarGapPartition U c) (hc : c ≤ 1) (hne : ∀ i, Q.E i ≠ 0) (n : ℕ) :
    matrixScalarCornerError Q n ≤ (1 - c) ^ n := by
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc
  let K : NNReal := ⟨(1 - c) ^ n, pow_nonneg h1c n⟩
  change (↑(Finset.univ.sup (fun i : Fin Q.n => ‖matrixCornerMarkovError U (Q.E i) n‖₊)) : ℝ) ≤ ↑K
  apply NNReal.coe_le_coe.mpr
  refine Finset.sup_le fun i _ => ?_
  apply NNReal.coe_le_coe.mp
  apply ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg h1c n)
  intro ξ
  have hP : IsStarProjection (Q.E i) := Q.projection i
  have hPne : Q.E i ≠ 0 := hne i
  let X : CMatrix d := (finiteMatrixHilbertEquiv d).symm ξ.val
  have hXmem : Q.E i * X = X ∧ X * Q.E i = X := by
    rcases ξ.prop with ⟨Y, hY, hYX⟩
    have hEq : Y = X := (finiteMatrixHilbertEquiv d).injective (by simpa [X] using hYX)
    rwa [← hEq]
  let Z : CMatrix d := X - (normalizedTrace X / normalizedTrace (Q.E i)) • Q.E i
  have hZleft : Q.E i * Z = Z := by
    simp only [Z, mul_sub, mul_smul_comm, hXmem.1, hP.isIdempotentElem.eq]
  have hZright : Z * Q.E i = Z := by
    simp only [Z, sub_mul, smul_mul_assoc, hXmem.2, hP.isIdempotentElem.eq]
  have hZtr : normalizedTrace Z = 0 := by
    simp only [Z, normalizedTrace_sub, normalizedTrace_smul,
      div_mul_cancel₀ _ (normalizedTrace_projection_ne_zero hP hPne), sub_self]
  -- Lazy Markov fixes Q.E i (since Q.E i commutes with every U j)
  have hMP : (matrixLazyMarkov U ^ n) (Q.E i) = Q.E i := by
    have h1 := Q.markov_pow_bimodule n (Q.E i) 1 1 (matrixPartitionScalarAlgebra_projection_mem Q.E i)
      (one_mem _)
    simpa [matrixLazyMarkov_pow_one] using h1
  have hMZ : (matrixLazyMarkov U ^ n) X - (normalizedTrace X / normalizedTrace (Q.E i)) • Q.E i =
      (matrixLazyMarkov U ^ n) Z := by
    simp only [Z, map_sub, map_smul, hMP]
  -- Apply positive_invariant_pow_norm_le on S = {Y ∈ corner(Q.E i) | normalizedTrace Y = 0}
  let S0 : Submodule ℂ (CMatrix d) := {
    carrier := {Y | Q.E i * Y = Y ∧ Y * Q.E i = Y ∧ normalizedTrace Y = 0}
    zero_mem' := ⟨mul_zero (Q.E i), zero_mul (Q.E i), by simp [normalizedTrace]⟩
    add_mem' := fun h1 h2 => ⟨by rw [mul_add, h1.1, h2.1], by rw [add_mul, h1.2.1, h2.2.1],
      by rw [normalizedTrace_add, h1.2.2, h2.2.2, add_zero]⟩
    smul_mem' := fun a _ h1 => ⟨by rw [mul_smul_comm, h1.1], by rw [smul_mul_assoc, h1.2.1],
      by rw [normalizedTrace_smul, h1.2.2, mul_zero]⟩ }
  let S : Submodule ℂ (FiniteMatrixHilbert d) := S0.map (finiteMatrixHilbertEquiv d).toLinearMap
  letI : CompleteSpace (FiniteMatrixHilbert d) := FiniteDimensional.complete ℂ _
  letI : CompleteSpace S := FiniteDimensional.complete ℂ _
  let T := lazyHilbertAverage (fun j => matrixConjugationHilbertEquiv (U j))
  have hinv : ∀ y ∈ S, T y ∈ S := by
    rintro _ ⟨Y, ⟨hYl, hYr, hYt⟩, rfl⟩
    refine ⟨matrixLazyMarkov U Y, ?_, by simpa [T] using matrixLazyMarkov_hilbert U Y⟩
    have h1 := Q.markov_pow_bimodule 1 (Q.E i) Y (Q.E i)
      (matrixPartitionScalarAlgebra_projection_mem Q.E i)
      (matrixPartitionScalarAlgebra_projection_mem Q.E i)
    simp only [pow_one, hYl, hYr] at h1
    refine ⟨?_, ?_, by rw [matrixLazyMarkov_trace, hYt]⟩
    · calc Q.E i * matrixLazyMarkov U Y = Q.E i * (Q.E i * matrixLazyMarkov U Y * Q.E i) := by rw [← h1]
        _ = (Q.E i * Q.E i) * matrixLazyMarkov U Y * Q.E i := by simp only [mul_assoc]
        _ = matrixLazyMarkov U Y := by rw [hP.isIdempotentElem.eq]; exact h1.symm
    · calc matrixLazyMarkov U Y * Q.E i = (Q.E i * matrixLazyMarkov U Y * Q.E i) * Q.E i := by rw [← h1]
        _ = Q.E i * matrixLazyMarkov U Y * (Q.E i * Q.E i) := by simp only [mul_assoc]
        _ = matrixLazyMarkov U Y := by rw [hP.isIdempotentElem.eq]; exact h1.symm
  have hform : ∀ y ∈ S, (inner ℂ y (T y)).re ≤ (1 - c) * ‖y‖ ^ 2 := by
    rintro _ ⟨Y, ⟨hYl, hYr, hYt⟩, rfl⟩
    have hg := Q.scalar_gap i hPne Y hYl hYr
    rw [hYt, zero_div, zero_smul, sub_zero, ← matrixLazyMarkov_energy, mul_sub, normalizedTrace_sub,
      Complex.sub_re, normalizedTrace_gram, Complex.ofReal_re] at hg
    change (inner ℂ (finiteMatrixHilbertEquiv d Y) (T (finiteMatrixHilbertEquiv d Y))).re ≤
      (1 - c) * ‖finiteMatrixHilbertEquiv d Y‖ ^ 2
    rw [← matrixLazyMarkov_hilbert, finiteMatrixHilbert_inner, finiteMatrixHilbert_norm]
    linarith
  have hdecay := positive_invariant_pow_norm_le T S hinv (lazyHilbertAverage_nonneg _) h1c hform n
    (finiteMatrixHilbertEquiv d Z) ⟨Z, ⟨hZleft, hZright, hZtr⟩, rfl⟩
  rw [← matrixLazyMarkov_pow_hilbert, finiteMatrixHilbert_norm, finiteMatrixHilbert_norm] at hdecay
  -- Finally, hsNorm Z ≤ hsNorm X by orthogonality of Z and Q.E i (since tr(P* Z) = tr(Z) = 0)
  have hZX_le : hsNorm Z ≤ hsNorm X := by
    have hPZ : normalizedTrace (star (Q.E i) * Z) = 0 := by
      rw [hP.isSelfAdjoint.star_eq, hZleft, hZtr]
    have hZP : normalizedTrace (star Z * Q.E i) = 0 := by
      have := congrArg star hPZ
      rw [← normalizedTrace_star, star_mul, star_star, star_zero] at this
      exact this
    have hXsplit : X = Z + (normalizedTrace X / normalizedTrace (Q.E i)) • Q.E i := by simp [Z]
    have hpyth : hsNorm X ^ 2 = hsNorm Z ^ 2 +
        hsNorm ((normalizedTrace X / normalizedTrace (Q.E i)) • Q.E i) ^ 2 := by
      have h1 := congrArg Complex.re (normalizedTrace_gram X)
      conv_lhs at h1 => rw [hXsplit]
      have hexp : normalizedTrace (star (Z + (normalizedTrace X / normalizedTrace (Q.E i)) • Q.E i) *
            (Z + (normalizedTrace X / normalizedTrace (Q.E i)) • Q.E i)) =
          normalizedTrace (star Z * Z) +
          normalizedTrace (star ((normalizedTrace X / normalizedTrace (Q.E i)) • Q.E i) *
            ((normalizedTrace X / normalizedTrace (Q.E i)) • Q.E i)) := by
        simp only [star_add, add_mul, mul_add, normalizedTrace_add]
        have hc1 : normalizedTrace (star Z * ((normalizedTrace X / normalizedTrace (Q.E i)) • Q.E i)) = 0 := by
          rw [mul_smul_comm, normalizedTrace_smul, hZP, mul_zero]
        have hc2 : normalizedTrace (star ((normalizedTrace X / normalizedTrace (Q.E i)) • Q.E i) * Z) = 0 := by
          rw [star_smul, smul_mul_assoc, normalizedTrace_smul, hPZ, mul_zero]
        rw [hc1, hc2, add_zero, zero_add]
      rw [hexp, Complex.add_re, normalizedTrace_gram, normalizedTrace_gram,
        Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re] at h1
      exact h1.symm
    nlinarith [hsNorm_nonneg Z, hsNorm_nonneg X,
      sq_nonneg (hsNorm ((normalizedTrace X / normalizedTrace (Q.E i)) • Q.E i))]
  have hLHS : ‖matrixCornerMarkovError U (Q.E i) n ξ‖ = hsNorm ((matrixLazyMarkov U ^ n) Z) := by
    change ‖finiteMatrixHilbertEquiv d ((matrixLazyMarkov U ^ n) X -
      (normalizedTrace X / normalizedTrace (Q.E i)) • Q.E i)‖ = _
    rw [hMZ, finiteMatrixHilbert_norm]
  have hRHS : ‖ξ‖ = hsNorm X := by
    rw [← finiteMatrixHilbert_norm d X]
    change ‖ξ.val‖ = ‖finiteMatrixHilbertEquiv d ((finiteMatrixHilbertEquiv d).symm ξ.val)‖
    rw [(finiteMatrixHilbertEquiv d).apply_symm_apply]
  rw [hLHS, hRHS]
  exact hdecay.trans (mul_le_mul_of_nonneg_left hZX_le (pow_nonneg h1c n))

end CornerMixing

end MIPStar.Connes.MatrixKit

namespace MIPStar.Connes.AltPort

export MatrixKit (
  matrixFrameLift matrixFrameLift_mul matrixFrameLift_star matrixFrameLift_add
  matrixFrameLift_sub matrixFrameLift_smul matrixFrameLift_one matrixFrameLift_trace
  matrixFrameLift_hsNorm matrixFrameLift_compression matrixFrameCompression_gram_le_one
  matrixCoordinateEnergy_corner_cheeger
  MatrixScalarGapPartition normalizedTrace_projection_ne_zero
  exists_matrixScalarGapPartition_refinement
  matrixPartitionScalarSum matrixPartitionScalarAlgebra matrixPartitionScalarAlgebra_projection_mem
  matrixLazyMarkov_pow_bimodule matrixLazyMarkov_pow_pairing
  matrixCornerSubmodule matrixCornerHilbert matrixCornerTraceScalar
  matrixCornerMapError matrixCornerMarkovError matrixScalarCornerError
  matrixScalarMixingError matrixScalarMixingError_nonneg matrixScalarMixingError_hsNorm_le
)

end MIPStar.Connes.AltPort
