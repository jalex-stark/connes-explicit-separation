/- MatrixKit: derived from Gao-Yu-Zhi, explicit-linear-system-game-formalization,
   https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization
   commit 714041680d5a7125d0f475d63241e433fce65713.  Rewritten against Mathlib by
   an AI agent with their files in view; many lines coincide with theirs.  Not
   independent work.  See third_party/gao-yu-zhi/README.md. -/
module

public import GaoYuZhi.MatrixKit.Basic
public import GaoYuZhi.MatrixKit.Finite
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.NoncommRing

/-!
# MatrixKit.Markov

Mathlib-native proofs for unitary conjugation, lazy Markov averaging on
Hilbert spaces and finite matrices, coordinate and intertwining energies, CP map
Schwarz / norm bounds, UCP heat-flow energy drop and weak-gap exponential decay,
random-sign matrix sums, and unitary doubling.
-/

@[expose] public section

namespace MIPStar.Connes.MatrixKit

open Finset
open scoped BigOperators Matrix MatrixOrder ComplexOrder CStarAlgebra

/-! ## Lazy Markov Weight & Hilbert-Space Lazy Average -/

noncomputable def lazyMarkovWeight (h : Nat) : ℝ := (4 * (h : ℝ))⁻¹

theorem lazyMarkovWeight_nonneg (h : Nat) : 0 ≤ lazyMarkovWeight h := by
  unfold lazyMarkovWeight; positivity

theorem lazyMarkovWeight_mul_card (h : Nat) [NeZero h] : lazyMarkovWeight h * (h : ℝ) = 1 / 4 := by
  have hh : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  unfold lazyMarkovWeight
  field_simp

section LazyHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {h : Nat} (V : Fin h → (H ≃ₗᵢ[ℂ] H))

noncomputable def lazyHilbertAverage : H →L[ℂ] H :=
  ((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H +
    (lazyMarkovWeight h : ℂ) • ∑ j,
      ((V j).toLinearIsometry.toContinuousLinearMap +
        (V j).symm.toLinearIsometry.toContinuousLinearMap)

omit [CompleteSpace H] in
theorem lazyHilbertAverage_apply (x : H) :
    lazyHilbertAverage V x =
      ((1 / 2 : ℝ) : ℂ) • x + (lazyMarkovWeight h : ℂ) • ∑ j, (V j x + (V j).symm x) := by
  simp [lazyHilbertAverage]

omit [CompleteSpace H] in
theorem lazyHilbertAverage_isSymmetric : (lazyHilbertAverage V).IsSymmetric := by
  intro x y
  change inner ℂ (lazyHilbertAverage V x) y = inner ℂ x (lazyHilbertAverage V y)
  simp only [lazyHilbertAverage_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_sum, sum_inner, Complex.conj_ofReal]
  congr 1
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [show inner ℂ (V j x) y = inner ℂ x ((V j).symm y) by
      simpa using (V j).inner_map_map x ((V j).symm y),
    show inner ℂ ((V j).symm x) y = inner ℂ x (V j y) by
      simpa using (V j).symm.inner_map_map x (V j y),
    add_comm]

theorem lazyHilbertAverage_isSelfAdjoint : IsSelfAdjoint (lazyHilbertAverage V) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (lazyHilbertAverage_isSymmetric V)

omit [CompleteSpace H] in
theorem lazyHilbertAverage_energy_identity [NeZero h] (x : H) :
    (inner ℂ x ((1 - lazyHilbertAverage V) x)).re =
      lazyMarkovWeight h * ∑ j, ‖V j x - x‖ ^ 2 := by
  have hcard : lazyMarkovWeight h * (h : ℝ) = 1 / 4 := lazyMarkovWeight_mul_card h
  have hself : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  have hterm : ∀ j : Fin h,
      ‖V j x - x‖ ^ 2 = 2 * ‖x‖ ^ 2 - (inner ℂ x (V j x) + inner ℂ x ((V j).symm x)).re := by
    intro j
    have hnorm : ‖V j x‖ = ‖x‖ := (V j).norm_map x
    have hsym : inner ℂ (V j x) x = inner ℂ x ((V j).symm x) := by
      simpa using (V j).inner_map_map x ((V j).symm x)
    have hconj : (inner ℂ (V j x) x).re = (inner ℂ x (V j x)).re := by
      have := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) (V j x) x)
      simpa only [Complex.conj_re] using this.symm
    rw [norm_sub_sq (𝕜 := ℂ), hnorm, RCLike.re_to_complex, Complex.add_re, ← hsym, hconj]
    ring
  calc (inner ℂ x ((1 - lazyHilbertAverage V) x)).re
      = ‖x‖ ^ 2 - (inner ℂ x (lazyHilbertAverage V x)).re := by
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right,
          Complex.sub_re, hself]
    _ = (1 / 2 : ℝ) * ‖x‖ ^ 2 - lazyMarkovWeight h *
          ∑ j, (inner ℂ x (V j x) + inner ℂ x ((V j).symm x)).re := by
        rw [lazyHilbertAverage_apply, inner_add_right, inner_smul_right, inner_smul_right,
          Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hself,
          inner_sum, Complex.re_sum]
        simp_rw [inner_add_right]
        ring
    _ = lazyMarkovWeight h * ∑ j, ‖V j x - x‖ ^ 2 := by
        simp_rw [hterm, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        nlinarith [hcard]

theorem lazyHilbertAverage_nonneg [NeZero h] : 0 ≤ lazyHilbertAverage V := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨lazyHilbertAverage_isSymmetric V, fun x => ?_⟩
  have hcard : lazyMarkovWeight h * (h : ℝ) = 1 / 4 := lazyMarkovWeight_mul_card h
  have hself : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  have hterm : ∀ j : Fin h,
      0 ≤ 2 * ‖x‖ ^ 2 + (inner ℂ x (V j x) + inner ℂ x ((V j).symm x)).re := by
    intro j
    have hnorm : ‖V j x‖ = ‖x‖ := (V j).norm_map x
    have hsym : inner ℂ (V j x) x = inner ℂ x ((V j).symm x) := by
      simpa using (V j).inner_map_map x ((V j).symm x)
    have hconj : (inner ℂ (V j x) x).re = (inner ℂ x (V j x)).re := by
      have := congrArg Complex.re (inner_conj_symm (𝕜 := ℂ) (V j x) x)
      simpa only [Complex.conj_re] using this.symm
    have hsq := norm_add_sq (𝕜 := ℂ) (V j x) x
    rw [hnorm, RCLike.re_to_complex] at hsq
    rw [Complex.add_re, ← hsym, hconj]
    nlinarith [sq_nonneg ‖V j x + x‖]
  have hsymV : inner ℂ (lazyHilbertAverage V x) x = inner ℂ x (lazyHilbertAverage V x) :=
    lazyHilbertAverage_isSymmetric V x x
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, hsymV,
    lazyHilbertAverage_apply, inner_add_right,
    inner_smul_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    hself, inner_sum, Complex.re_sum]
  simp_rw [inner_add_right]
  have hsum : 0 ≤ ∑ j, (2 * ‖x‖ ^ 2 + (inner ℂ x (V j x) + inner ℂ x ((V j).symm x)).re) :=
    sum_nonneg fun j _ => hterm j
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hw := lazyMarkovWeight_nonneg h
  nlinarith [mul_nonneg hw hsum, hcard]

theorem lazyHilbertAverage_le_one [NeZero h] : lazyHilbertAverage V ≤ 1 := by
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive]
  have h1sa : IsSelfAdjoint (1 : H →L[ℂ] H) := star_one _
  have hsym : (1 - lazyHilbertAverage V).IsSymmetric :=
    (IsSelfAdjoint.sub h1sa (lazyHilbertAverage_isSelfAdjoint V)).isSymmetric
  refine ⟨hsym, fun x => ?_⟩
  have hsymx : inner ℂ ((1 - lazyHilbertAverage V) x) x = inner ℂ x ((1 - lazyHilbertAverage V) x) :=
    hsym x x
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, hsymx,
    lazyHilbertAverage_energy_identity V x]
  exact mul_nonneg (lazyMarkovWeight_nonneg h) (sum_nonneg fun _ _ => sq_nonneg _)

omit [CompleteSpace H] in
theorem lazyHilbertAverage_norm_le_one [NeZero h] : ‖lazyHilbertAverage V‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  rw [one_mul, lazyHilbertAverage_apply]
  calc ‖((1 / 2 : ℝ) : ℂ) • y + (lazyMarkovWeight h : ℂ) • ∑ j, (V j y + (V j).symm y)‖
      ≤ ‖((1 / 2 : ℝ) : ℂ) • y‖ + ‖(lazyMarkovWeight h : ℂ) • ∑ j, (V j y + (V j).symm y)‖ :=
        norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * ‖y‖ + lazyMarkovWeight h * ∑ j, (‖V j y‖ + ‖(V j).symm y‖) := by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_nonneg (lazyMarkovWeight_nonneg h)]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (lazyMarkovWeight_nonneg h))
        exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => norm_add_le _ _)
    _ = ‖y‖ := by
        simp_rw [(V _).norm_map, (V _).symm.norm_map, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [← mul_assoc, lazyMarkovWeight_mul_card h]
        ring

end LazyHilbert

/-! ## Finite Positive Operator Power & Heat Bounds -/

section HeatHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem finitePositivePower_energy_pairing (T : H →L[ℂ] H) (hT0 : 0 ≤ T) (n : ℕ) (x : H) :
    inner ℂ ((T ^ n) x) ((1 - T) ((T ^ n) x)) = inner ℂ x ((T ^ (2 * n) * (1 - T)) x) := by
  have hs : IsSelfAdjoint T := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hT0).isSelfAdjoint
  have hsn : IsSelfAdjoint (T ^ n) := hs.pow n
  have h1 : inner ℂ ((T ^ n) x) ((1 - T) ((T ^ n) x)) =
      inner ℂ x ((T ^ n) ((1 - T) ((T ^ n) x))) := hsn.isSymmetric x _
  rw [h1, ← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply]
  congr 2
  have hcomm : Commute (1 - T) (T ^ n) := (Commute.one_left T).sub_left rfl |>.pow_right n
  calc T ^ n * ((1 - T) * T ^ n)
      = T ^ n * (T ^ n * (1 - T)) := by rw [hcomm.eq]
    _ = (T ^ n * T ^ n) * (1 - T) := by rw [mul_assoc]
    _ = T ^ (2 * n) * (1 - T) := by rw [← pow_add, two_mul]

private theorem positive_pow_nonneg (T : H →L[ℂ] H) (hT0 : 0 ≤ T) : ∀ k : ℕ, 0 ≤ T ^ k := by
  have hs : IsSelfAdjoint T := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hT0).isSelfAdjoint
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simpa using hT0
    | k + 2 =>
      have he : T ^ (k + 2) = star T * T ^ k * T := by
        rw [hs.star_eq, pow_succ, pow_succ']
      rw [he]
      exact star_left_conjugate_nonneg (ih k (by omega)) T

theorem finitePositivePower_complement_antitone (T : H →L[ℂ] H) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) : T ^ n * (1 - T) ≤ T ^ m * (1 - T) := by
  have hs : IsSelfAdjoint T := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hT0).isSelfAdjoint
  have hstep : ∀ k : ℕ, T ^ (k + 1) * (1 - T) ≤ T ^ k * (1 - T) := fun k => by
    apply sub_nonneg.mp
    have he : T ^ k * (1 - T) - T ^ (k + 1) * (1 - T) = star (1 - T) * T ^ k * (1 - T) := by
      rw [star_sub, star_one, hs.star_eq]
      have hcomm : Commute T (T ^ k) := Commute.pow_right rfl k
      calc T ^ k * (1 - T) - T ^ (k + 1) * (1 - T)
          = T ^ k * (1 - T) - (T ^ k * T) * (1 - T) := by rw [pow_succ]
        _ = T ^ k * (1 - T) - (T * T ^ k) * (1 - T) := by rw [hcomm.eq]
        _ = (1 - T) * T ^ k * (1 - T) := by noncomm_ring
    rw [he]
    exact star_left_conjugate_nonneg (positive_pow_nonneg T hT0 k) (1 - T)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (hstep (m + d)).trans ih

theorem finitePositivePower_geometric_bound (T : H →L[ℂ] H) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (n : ℕ) :
    n • (T ^ n * (1 - T)) ≤ 1 - T ^ n := by
  have hgeom : ∑ k ∈ range n, T ^ k * (1 - T) = 1 - T ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, mul_sub, mul_one, ← pow_succ]
      abel
  rw [← hgeom]
  calc n • (T ^ n * (1 - T))
      = ∑ _k ∈ range n, T ^ n * (1 - T) := by simp [sum_const]
    _ ≤ ∑ k ∈ range n, T ^ k * (1 - T) :=
        sum_le_sum fun k hk => finitePositivePower_complement_antitone T hT0 hT1
          (Nat.le_of_lt (mem_range.mp hk))

theorem finitePositivePower_energy_drop (T : H →L[ℂ] H) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (x : H) :
    (inner ℂ (T x) ((1 - T) (T x))).re ≤ (inner ℂ x ((1 - T) x)).re - ‖(1 - T) x‖ ^ 2 := by
  have hsT := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hT0).isSelfAdjoint
  have hA := (ContinuousLinearMap.nonneg_iff_isPositive _).mp (sub_nonneg.mpr hT1)
  have hid : (1 - T) - (1 - T) ^ 2 - T ^ 2 * (1 - T) = star (1 - T) * T * (1 - T) := by
    rw [star_sub, star_one, hsT.star_eq]; noncomm_ring
  have hop : T ^ 2 * (1 - T) ≤ (1 - T) - (1 - T) ^ 2 := by
    apply sub_nonneg.mp; rw [hid]; exact star_left_conjugate_nonneg hT0 (1 - T)
  have hh := operator_re_inner_mono hop x
  have hp := finitePositivePower_energy_pairing T hT0 1 x
  simp only [mul_one, pow_one] at hp
  have hs := hA.inner_left_eq_inner_right x ((1 - T) x)
  have hn : (inner ℂ x (((1 - T : H →L[ℂ] H) ^ 2) x)).re = ‖(1 - T) x‖ ^ 2 := by
    rw [pow_two, ContinuousLinearMap.mul_apply, ← hs]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hexp : (inner ℂ x (((1 - T) - (1 - T) ^ 2 : H →L[ℂ] H) x)).re =
      (inner ℂ x ((1 - T) x)).re - ‖(1 - T) x‖ ^ 2 := by
    rw [ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re, hn]
  rw [hp]
  linarith

end HeatHilbert

/-! ## Unitary Conjugation & Lazy Markov on `CMatrix d` -/

section UnitaryConj
variable {d : Nat}

theorem commute_unitary_iff_star_left_conjugate {A : Type*} [Monoid A] [StarMul A] {u x : A}
    (hu : u ∈ unitary A) : Commute u x ↔ star u * x * u = x := by
  constructor
  · intro h; rw [mul_assoc, ← h.eq, ← mul_assoc, (Unitary.mem_iff.mp hu).1, one_mul]
  · intro h
    calc u * x = u * (star u * x * u) := by rw [h]
      _ = (u * star u) * x * u := by simp only [mul_assoc]
      _ = x * u := by rw [(Unitary.mem_iff.mp hu).2, one_mul]

theorem commute_unitary_iff_star_right_conjugate {A : Type*} [Monoid A] [StarMul A] {u x : A}
    (hu : u ∈ unitary A) : Commute u x ↔ u * x * star u = x := by
  constructor
  · intro h; rw [h.eq, mul_assoc, (Unitary.mem_iff.mp hu).2, mul_one]
  · intro h
    calc u * x = (u * x * star u) * u := by rw [mul_assoc, (Unitary.mem_iff.mp hu).1, mul_one]
      _ = x * u := by rw [h]

noncomputable def matrixUnitaryConjugation (U : UnitaryMatrix d) : CMatrix d →ₗ[ℂ] CMatrix d where
  toFun X := U.val * X * star U.val
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' c X := by simp

@[simp] theorem matrixUnitaryConjugation_apply (U : UnitaryMatrix d) (X : CMatrix d) :
    matrixUnitaryConjugation U X = U.val * X * star U.val := rfl

@[simp] theorem matrixUnitaryConjugation_one (U : UnitaryMatrix d) :
    matrixUnitaryConjugation U 1 = 1 := by
  simp [matrixUnitaryConjugation, U.prop.2]

theorem matrixUnitaryConjugation_mul (V : UnitaryMatrix d) (X Y : CMatrix d) :
    matrixUnitaryConjugation V (X * Y) =
      matrixUnitaryConjugation V X * matrixUnitaryConjugation V Y := by
  simp only [matrixUnitaryConjugation_apply, mul_assoc]
  rw [← mul_assoc (star V.val) V.val, V.prop.1, one_mul]

theorem matrixUnitaryConjugation_inv (U : UnitaryMatrix d) (X : CMatrix d) :
    matrixUnitaryConjugation U⁻¹ (matrixUnitaryConjugation U X) = X := by
  change star U.val * (U.val * X * star U.val) * star (star U.val) = X
  calc star U.val * (U.val * X * star U.val) * star (star U.val)
      = (star U.val * U.val) * X * (star U.val * U.val) := by rw [star_star]; simp only [mul_assoc]
    _ = 1 * X * 1 := by rw [U.prop.1]
    _ = X := by rw [one_mul, mul_one]

theorem matrixUnitaryConjugation_nonneg (U : UnitaryMatrix d) {X : CMatrix d} (hX : 0 ≤ X) :
    0 ≤ matrixUnitaryConjugation U X := by
  rw [matrixUnitaryConjugation_apply]
  have := star_left_conjugate_nonneg hX (star U.val)
  rwa [star_star] at this

@[simp] theorem matrixUnitaryConjugation_hsNorm (U : UnitaryMatrix d) (X : CMatrix d) :
    hsNorm (matrixUnitaryConjugation U X) = hsNorm X := by
  change hsNorm (U.val * X * (U⁻¹).val) = hsNorm X
  rw [hsNorm_mul_unitary _ U⁻¹, hsNorm_unitary_mul]

private theorem matrixUnitaryConjugation_matrixOpNorm_le (U : UnitaryMatrix d) (X : CMatrix d) :
    matrixOpNorm (matrixUnitaryConjugation U X) ≤ matrixOpNorm X := by
  calc matrixOpNorm (U.val * X * star U.val)
      ≤ matrixOpNorm (U.val * X) * matrixOpNorm (star U.val) := matrixOpNorm_mul_le _ _
    _ ≤ (matrixOpNorm U.val * matrixOpNorm X) * matrixOpNorm (star U.val) :=
        mul_le_mul_of_nonneg_right (matrixOpNorm_mul_le _ _) (matrixOpNorm_nonneg _)
    _ ≤ (1 * matrixOpNorm X) * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (matrixOpNorm_unitary_le U) (matrixOpNorm_nonneg _))
          (by rw [matrixOpNorm_star]; exact matrixOpNorm_unitary_le U) (matrixOpNorm_nonneg _)
          (mul_nonneg zero_le_one (matrixOpNorm_nonneg X))
    _ = matrixOpNorm X := by ring

@[simp] theorem matrixUnitaryConjugation_matrixOpNorm (U : UnitaryMatrix d) (X : CMatrix d) :
    matrixOpNorm (matrixUnitaryConjugation U X) = matrixOpNorm X := by
  apply le_antisymm (matrixUnitaryConjugation_matrixOpNorm_le U X)
  have h := matrixUnitaryConjugation_matrixOpNorm_le U⁻¹ (matrixUnitaryConjugation U X)
  rwa [matrixUnitaryConjugation_inv] at h

@[simp] theorem matrixUnitaryConjugation_trace (U : UnitaryMatrix d) (X : CMatrix d) :
    normalizedTrace (matrixUnitaryConjugation U X) = normalizedTrace X := by
  rw [matrixUnitaryConjugation_apply, normalizedTrace_mul_comm, ← mul_assoc, U.prop.1, one_mul]

theorem matrixUnitaryConjugation_pairing (U : UnitaryMatrix d) (X Y : CMatrix d) :
    normalizedTrace (star (matrixUnitaryConjugation U X) * Y) =
      normalizedTrace (star X * matrixUnitaryConjugation U⁻¹ Y) := by
  change normalizedTrace (star (U.val * X * star U.val) * Y) =
    normalizedTrace (star X * (star U.val * Y * star (star U.val)))
  simp only [star_mul, star_star, mul_assoc]
  rw [normalizedTrace_mul_comm U.val]
  simp only [mul_assoc]

theorem matrixUnitaryConjugation_sub_hsNorm (U : UnitaryMatrix d) (X : CMatrix d) :
    hsNorm (matrixUnitaryConjugation U X - X) = hsNorm (U.val * X - X * U.val) := by
  have he : (U.val * X - X * U.val) * (U⁻¹).val = matrixUnitaryConjugation U X - X := by
    change (U.val * X - X * U.val) * star U.val = U.val * X * star U.val - X
    rw [sub_mul, mul_assoc X, U.prop.2, mul_one]
  rw [← he, hsNorm_mul_unitary _ U⁻¹]

noncomputable def matrixConjugationHilbertEquiv [NeZero d] (U : UnitaryMatrix d) :
    FiniteMatrixHilbert d ≃ₗᵢ[ℂ] FiniteMatrixHilbert d where
  toLinearEquiv :=
    { toFun := fun x => finiteMatrixHilbertEquiv d (matrixUnitaryConjugation U ((finiteMatrixHilbertEquiv d).symm x))
      invFun := fun x => finiteMatrixHilbertEquiv d (matrixUnitaryConjugation U⁻¹ ((finiteMatrixHilbertEquiv d).symm x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun c x => by rw [map_smul, map_smul, map_smul]; rfl
      left_inv := fun x => by
        dsimp only
        rw [(finiteMatrixHilbertEquiv d).symm_apply_apply, matrixUnitaryConjugation_inv,
          (finiteMatrixHilbertEquiv d).apply_symm_apply]
      right_inv := fun x => by
        dsimp only
        rw [(finiteMatrixHilbertEquiv d).symm_apply_apply]
        have h : matrixUnitaryConjugation U (matrixUnitaryConjugation U⁻¹ ((finiteMatrixHilbertEquiv d).symm x)) =
            (finiteMatrixHilbertEquiv d).symm x := by
          simpa using matrixUnitaryConjugation_inv U⁻¹ ((finiteMatrixHilbertEquiv d).symm x)
        rw [h, (finiteMatrixHilbertEquiv d).apply_symm_apply] }
  norm_map' x := by
    change ‖finiteMatrixHilbertEquiv d (matrixUnitaryConjugation U ((finiteMatrixHilbertEquiv d).symm x))‖ = ‖x‖
    rw [finiteMatrixHilbert_norm, matrixUnitaryConjugation_hsNorm, ← finiteMatrixHilbert_norm]
    simp

end UnitaryConj

section LazyMatrix
variable {d h : Nat} (U : Fin h → UnitaryMatrix d)

noncomputable def matrixLazyMarkov : CMatrix d →ₗ[ℂ] CMatrix d :=
  ((1 / 2 : ℝ) : ℂ) • LinearMap.id +
    (lazyMarkovWeight h : ℂ) • ∑ j, (matrixUnitaryConjugation (U j) + matrixUnitaryConjugation (U j)⁻¹)

@[simp] theorem matrixLazyMarkov_apply (X : CMatrix d) :
    matrixLazyMarkov U X =
      ((1 / 2 : ℝ) : ℂ) • X +
        (lazyMarkovWeight h : ℂ) • ∑ j, (matrixUnitaryConjugation (U j) X + matrixUnitaryConjugation (U j)⁻¹ X) := by
  simp [matrixLazyMarkov, LinearMap.sum_apply]

noncomputable def matrixCoordinateEnergy (X : CMatrix d) : ℝ :=
  lazyMarkovWeight h * ∑ j, hsNorm ((U j).val * X - X * (U j).val) ^ 2

theorem matrixCoordinateEnergy_nonneg (X : CMatrix d) : 0 ≤ matrixCoordinateEnergy U X :=
  mul_nonneg (lazyMarkovWeight_nonneg h) (sum_nonneg fun _ _ => sq_nonneg _)

theorem continuous_hsNorm [NeZero d] : Continuous (hsNorm : CMatrix d → ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [matrixMapToHilbert_apply, LinearMap.id_apply, finiteMatrixHilbert_norm] using
    (matrixMapToHilbert (LinearMap.id : CMatrix d →ₗ[ℂ] CMatrix d)).continuous.norm

theorem matrixLazyMarkov_nonneg (X : CMatrix d) (hX : 0 ≤ X) : 0 ≤ matrixLazyMarkov U X := by
  rw [matrixLazyMarkov_apply, Complex.coe_smul, Complex.coe_smul]
  apply add_nonneg
  · exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hX
  · apply smul_nonneg (lazyMarkovWeight_nonneg h)
    exact Finset.sum_nonneg fun j _ =>
      add_nonneg (matrixUnitaryConjugation_nonneg (U j) hX)
        (matrixUnitaryConjugation_nonneg (U j)⁻¹ hX)

@[simp] theorem matrixLazyMarkov_one [NeZero h] : matrixLazyMarkov U 1 = 1 := by
  rw [matrixLazyMarkov_apply]
  have hsum : ∑ _j : Fin h, (matrixUnitaryConjugation (U _j) 1 + matrixUnitaryConjugation (U _j)⁻¹ 1) =
      (((h : ℂ) * 2) : ℂ) • (1 : CMatrix d) := by
    simp only [matrixUnitaryConjugation_one, sum_const, card_univ, Fintype.card_fin]
    rw [← two_smul ℂ (1 : CMatrix d), ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [hsum, smul_smul, ← add_smul]
  have hc : ((1 / 2 : ℝ) : ℂ) + (lazyMarkovWeight h : ℂ) * ((h : ℂ) * 2) = 1 := by
    have hr : lazyMarkovWeight h * (h : ℝ) = 1 / 4 := lazyMarkovWeight_mul_card h
    have hcr : (lazyMarkovWeight h : ℂ) * (h : ℂ) = ((1 / 4 : ℝ) : ℂ) := by exact_mod_cast hr
    calc ((1 / 2 : ℝ) : ℂ) + (lazyMarkovWeight h : ℂ) * ((h : ℂ) * 2)
        = ((1 / 2 : ℝ) : ℂ) + ((lazyMarkovWeight h : ℂ) * (h : ℂ)) * 2 := by ring
      _ = ((1 / 2 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * 2 := by rw [hcr]
      _ = 1 := by norm_num
  rw [hc, one_smul]

@[simp] theorem matrixLazyMarkov_trace [NeZero h] (X : CMatrix d) :
    normalizedTrace (matrixLazyMarkov U X) = normalizedTrace X := by
  rw [matrixLazyMarkov_apply, normalizedTrace_add, normalizedTrace_smul, normalizedTrace_smul,
    normalizedTrace_sum]
  simp only [normalizedTrace_add, matrixUnitaryConjugation_trace, ← two_mul, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr : lazyMarkovWeight h * (h : ℝ) = 1 / 4 := lazyMarkovWeight_mul_card h
  have hcr : (lazyMarkovWeight h : ℂ) * (h : ℂ) = ((1 / 4 : ℝ) : ℂ) := by exact_mod_cast hr
  calc ((1 / 2 : ℝ) : ℂ) * normalizedTrace X +
        (lazyMarkovWeight h : ℂ) * ((h : ℂ) * (2 * normalizedTrace X))
      = (((1 / 2 : ℝ) : ℂ) + ((lazyMarkovWeight h : ℂ) * (h : ℂ)) * 2) * normalizedTrace X := by ring
    _ = (((1 / 2 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * 2) * normalizedTrace X := by rw [hcr]
    _ = normalizedTrace X := by norm_num

theorem matrixLazyMarkov_hilbert [NeZero d] (X : CMatrix d) :
    finiteMatrixHilbertEquiv d (matrixLazyMarkov U X) =
      lazyHilbertAverage (fun j => matrixConjugationHilbertEquiv (U j)) (finiteMatrixHilbertEquiv d X) := by
  rw [lazyHilbertAverage_apply, matrixLazyMarkov_apply, map_add, map_smul, map_smul, map_sum]
  congr 2

theorem matrixLazyMarkov_pairing [NeZero d] (X Y : CMatrix d) :
    normalizedTrace (star (matrixLazyMarkov U X) * Y) =
      normalizedTrace (star X * matrixLazyMarkov U Y) := by
  have h : inner ℂ (lazyHilbertAverage (fun j => matrixConjugationHilbertEquiv (U j))
      (finiteMatrixHilbertEquiv d X)) (finiteMatrixHilbertEquiv d Y) =
      inner ℂ (finiteMatrixHilbertEquiv d X)
        (lazyHilbertAverage (fun j => matrixConjugationHilbertEquiv (U j))
          (finiteMatrixHilbertEquiv d Y)) :=
    lazyHilbertAverage_isSymmetric (fun j => matrixConjugationHilbertEquiv (U j))
      (finiteMatrixHilbertEquiv d X) (finiteMatrixHilbertEquiv d Y)
  simpa only [← matrixLazyMarkov_hilbert, finiteMatrixHilbert_inner] using h

theorem matrixLazyMarkov_energy [NeZero d] [NeZero h] (X : CMatrix d) :
    (normalizedTrace (star X * (X - matrixLazyMarkov U X))).re = matrixCoordinateEnergy U X := by
  have h := lazyHilbertAverage_energy_identity (fun j => matrixConjugationHilbertEquiv (U j))
    (finiteMatrixHilbertEquiv d X)
  have h1 : (1 - lazyHilbertAverage (fun j => matrixConjugationHilbertEquiv (U j)))
      (finiteMatrixHilbertEquiv d X) = finiteMatrixHilbertEquiv d (X - matrixLazyMarkov U X) := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, ← matrixLazyMarkov_hilbert, map_sub]
  rw [h1, finiteMatrixHilbert_inner] at h
  rw [h, matrixCoordinateEnergy]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have hsub : matrixConjugationHilbertEquiv (U j) (finiteMatrixHilbertEquiv d X) -
      finiteMatrixHilbertEquiv d X = finiteMatrixHilbertEquiv d (matrixUnitaryConjugation (U j) X - X) := by
    rw [map_sub]; rfl
  rw [hsub, finiteMatrixHilbert_norm, matrixUnitaryConjugation_sub_hsNorm]

theorem matrixLazyMarkov_hsNorm_le [NeZero d] [NeZero h] (X : CMatrix d) :
    hsNorm (matrixLazyMarkov U X) ≤ hsNorm X := by
  rw [← finiteMatrixHilbert_norm d (matrixLazyMarkov U X), matrixLazyMarkov_hilbert,
    ← finiteMatrixHilbert_norm d X]
  calc ‖lazyHilbertAverage (fun j => matrixConjugationHilbertEquiv (U j)) (finiteMatrixHilbertEquiv d X)‖
      ≤ ‖lazyHilbertAverage (fun j => matrixConjugationHilbertEquiv (U j))‖ *
          ‖finiteMatrixHilbertEquiv d X‖ := (lazyHilbertAverage _).le_opNorm _
    _ ≤ 1 * ‖finiteMatrixHilbertEquiv d X‖ :=
        mul_le_mul_of_nonneg_right (lazyHilbertAverage_norm_le_one _) (norm_nonneg _)
    _ = ‖finiteMatrixHilbertEquiv d X‖ := one_mul _

theorem matrixLazyMarkov_matrixOpNorm_le [NeZero h] (X : CMatrix d) :
    matrixOpNorm (matrixLazyMarkov U X) ≤ matrixOpNorm X := by
  rw [matrixLazyMarkov_apply]
  calc matrixOpNorm (((1 / 2 : ℝ) : ℂ) • X +
        (lazyMarkovWeight h : ℂ) • ∑ j, (matrixUnitaryConjugation (U j) X + matrixUnitaryConjugation (U j)⁻¹ X))
      ≤ matrixOpNorm (((1 / 2 : ℝ) : ℂ) • X) +
        matrixOpNorm ((lazyMarkovWeight h : ℂ) • ∑ j, (matrixUnitaryConjugation (U j) X + matrixUnitaryConjugation (U j)⁻¹ X)) :=
        matrixOpNorm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * matrixOpNorm X + lazyMarkovWeight h *
        ∑ j, (matrixOpNorm (matrixUnitaryConjugation (U j) X) + matrixOpNorm (matrixUnitaryConjugation (U j)⁻¹ X)) := by
        rw [matrixOpNorm_smul, matrixOpNorm_smul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_nonneg (lazyMarkovWeight_nonneg h)]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (lazyMarkovWeight_nonneg h))
        open scoped Matrix.Norms.L2Operator in
        exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => matrixOpNorm_add_le _ _)
    _ = matrixOpNorm X := by
        simp_rw [matrixUnitaryConjugation_matrixOpNorm, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        rw [← mul_assoc, lazyMarkovWeight_mul_card h]
        ring

theorem matrixLazyMarkov_defect_norm_sq_le [NeZero d] [NeZero h] (X : CMatrix d) :
    hsNorm (X - matrixLazyMarkov U X) ^ 2 ≤ (normalizedTrace (star X * (X - matrixLazyMarkov U X))).re := by
  let T := lazyHilbertAverage (fun j => matrixConjugationHilbertEquiv (U j))
  have hT0 : 0 ≤ T := lazyHilbertAverage_nonneg _
  have hT1 : T ≤ 1 := lazyHilbertAverage_le_one _
  have h1T0 : 0 ≤ 1 - T := sub_nonneg.mpr hT1
  have hsT : IsSelfAdjoint T := lazyHilbertAverage_isSelfAdjoint _
  have hs1T : IsSelfAdjoint (1 - T) := IsSelfAdjoint.sub (show IsSelfAdjoint (1 : FiniteMatrixHilbert d →L[ℂ] FiniteMatrixHilbert d) from star_one _) hsT
  have hsq : (1 - T) ^ 2 ≤ 1 - T := by
    apply sub_nonneg.mp
    have hid : (1 - T) - (1 - T) ^ 2 = star (1 - T) * T * (1 - T) + star T * (1 - T) * T := by
      rw [hs1T.star_eq, hsT.star_eq]; noncomm_ring
    rw [hid]
    exact add_nonneg (star_left_conjugate_nonneg hT0 (1 - T)) (star_left_conjugate_nonneg h1T0 T)
  have hle := operator_re_inner_mono hsq (finiteMatrixHilbertEquiv d X)
  have hsub : (1 - T) (finiteMatrixHilbertEquiv d X) =
      finiteMatrixHilbertEquiv d (X - matrixLazyMarkov U X) := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, ← matrixLazyMarkov_hilbert, map_sub]
  have hsym1T : inner ℂ ((1 - T) (finiteMatrixHilbertEquiv d X)) ((1 - T) (finiteMatrixHilbertEquiv d X)) =
      inner ℂ (finiteMatrixHilbertEquiv d X) ((1 - T) ((1 - T) (finiteMatrixHilbertEquiv d X))) :=
    hs1T.isSymmetric _ _
  have hnorm : (inner ℂ (finiteMatrixHilbertEquiv d X) (((1 - T) ^ 2 : FiniteMatrixHilbert d →L[ℂ] FiniteMatrixHilbert d) (finiteMatrixHilbertEquiv d X))).re =
      hsNorm (X - matrixLazyMarkov U X) ^ 2 := by
    rw [pow_two, ContinuousLinearMap.mul_apply, ← hsym1T, hsub]
    have hself := inner_self_eq_norm_sq (𝕜 := ℂ) (finiteMatrixHilbertEquiv d (X - matrixLazyMarkov U X))
    rwa [RCLike.re_to_complex, finiteMatrixHilbert_norm] at hself
  rw [hnorm, hsub, finiteMatrixHilbert_inner] at hle
  exact hle

theorem matrixLazyMarkov_fixed_iff [NeZero d] [NeZero h] (X : CMatrix d) :
    matrixLazyMarkov U X = X ↔ ∀ j, Commute (U j).val X := by
  constructor
  · intro hfix j
    have he := matrixLazyMarkov_energy U X
    rw [hfix, sub_self, mul_zero, normalizedTrace_zero, Complex.zero_re] at he
    have hw : 0 < lazyMarkovWeight h := by
      have hh : (0 : ℝ) < h := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne h))
      unfold lazyMarkovWeight; positivity
    have hsum : ∑ i, hsNorm ((U i).val * X - X * (U i).val) ^ 2 = 0 := by
      have := he.symm
      rw [matrixCoordinateEnergy] at this
      exact (mul_eq_zero.mp this).resolve_left hw.ne'
    have hj : hsNorm ((U j).val * X - X * (U j).val) ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum j (mem_univ j)
    have h0 : (U j).val * X - X * (U j).val = 0 :=
      (hsNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp hj)
    exact sub_eq_zero.mp h0
  · intro hcomm
    have h0 : matrixCoordinateEnergy U X = 0 := by
      rw [matrixCoordinateEnergy]
      have : ∀ j, (U j).val * X - X * (U j).val = 0 := fun j => sub_eq_zero.mpr (hcomm j)
      simp [this]
    have hd := matrixLazyMarkov_defect_norm_sq_le U X
    rw [matrixLazyMarkov_energy, h0] at hd
    have hsq : hsNorm (X - matrixLazyMarkov U X) = 0 := by
      nlinarith [hsNorm_nonneg (X - matrixLazyMarkov U X)]
    exact (sub_eq_zero.mp ((hsNorm_eq_zero_iff _).mp hsq)).symm

theorem matrixCoordinateEnergy_le_hsNorm_sq [NeZero d] [NeZero h] (X : CMatrix d) :
    matrixCoordinateEnergy U X ≤ hsNorm X ^ 2 := by
  have hp := operator_re_inner_mono (lazyHilbertAverage_nonneg (fun j => matrixConjugationHilbertEquiv (U j)))
    (finiteMatrixHilbertEquiv d X)
  rw [ContinuousLinearMap.zero_apply, inner_zero_right, Complex.zero_re,
    ← matrixLazyMarkov_hilbert, finiteMatrixHilbert_inner] at hp
  rw [← matrixLazyMarkov_energy, mul_sub, normalizedTrace_sub, Complex.sub_re,
    normalizedTrace_gram, Complex.ofReal_re]
  linarith

theorem matrixCoordinateEnergy_sqrt_le_hsNorm [NeZero d] [NeZero h] (X : CMatrix d) :
    Real.sqrt (matrixCoordinateEnergy U X) ≤ hsNorm X :=
  Real.sqrt_le_iff.mpr ⟨hsNorm_nonneg X, matrixCoordinateEnergy_le_hsNorm_sq U X⟩

/-! ## Powers of `matrixLazyMarkov` & Completely Positive Map Structure -/

theorem matrixLazyMarkov_pow_hilbert [NeZero d] (k : Nat) (X : CMatrix d) :
    finiteMatrixHilbertEquiv d ((matrixLazyMarkov U ^ k) X) =
      (lazyHilbertAverage (fun j => matrixConjugationHilbertEquiv (U j)) ^ k)
        (finiteMatrixHilbertEquiv d X) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, matrixLazyMarkov_hilbert, ih, pow_succ',
      ContinuousLinearMap.mul_apply]

theorem matrixLazyMarkov_pow_hsNorm_le [NeZero d] [NeZero h] (k : Nat) (X : CMatrix d) :
    hsNorm ((matrixLazyMarkov U ^ k) X) ≤ hsNorm X := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (matrixLazyMarkov_hsNorm_le U _).trans ih

theorem matrixLazyMarkov_pow_matrixOpNorm_le [NeZero h] (k : Nat) (X : CMatrix d) :
    matrixOpNorm ((matrixLazyMarkov U ^ k) X) ≤ matrixOpNorm X := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (matrixLazyMarkov_matrixOpNorm_le U _).trans ih

@[simp] theorem matrixLazyMarkov_pow_one [NeZero h] (k : Nat) :
    (matrixLazyMarkov U ^ k) 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, matrixLazyMarkov_one]

@[simp] theorem matrixLazyMarkov_pow_trace [NeZero h] (k : Nat) (X : CMatrix d) :
    normalizedTrace ((matrixLazyMarkov U ^ k) X) = normalizedTrace X := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, matrixLazyMarkov_trace, ih]

open scoped MIPStar.Connes.AltPort.CPCompat in
theorem matrixUnitaryConjugation_amplification_nonneg (V : UnitaryMatrix d) (k : Nat)
    (M : CStarMatrix (Fin k) (Fin k) (CMatrix d)) (hM : 0 ≤ M) :
    0 ≤ M.map (matrixUnitaryConjugation V) := by
  let D : CStarMatrix (Fin k) (Fin k) (CMatrix d) :=
    CStarMatrix.ofMatrix (Matrix.diagonal (fun _ => star V.val))
  have hmap : M.map (matrixUnitaryConjugation V) = star D * M * D := by
    apply CStarMatrix.ext; intro i j
    simp [D, CStarMatrix.mul_apply, Matrix.diagonal, matrixUnitaryConjugation_apply,
      CStarMatrix.star_eq_conjTranspose, apply_ite star, star_star]
  rw [hmap]
  exact star_left_conjugate_nonneg hM D

open scoped MIPStar.Connes.AltPort.CPCompat in
theorem matrixLazyMarkov_amplification_nonneg (k : Nat)
    (M : CStarMatrix (Fin k) (Fin k) (CMatrix d)) (hM : 0 ≤ M) :
    0 ≤ M.map (matrixLazyMarkov U) := by
  have he : M.map (matrixLazyMarkov U) =
      (1 / 2 : ℝ) • M +
        lazyMarkovWeight h •
          ∑ j, (M.map (matrixUnitaryConjugation (U j)) + M.map (matrixUnitaryConjugation (U j)⁻¹)) := by
    apply CStarMatrix.ext; intro i j
    change matrixLazyMarkov U (M i j) =
      (1 / 2 : ℝ) • M i j +
        lazyMarkovWeight h •
          (∑ j, (M.map (matrixUnitaryConjugation (U j)) + M.map (matrixUnitaryConjugation (U j)⁻¹))) i j
    have hsum : ∀ s : Finset (Fin h),
        (∑ l ∈ s, (M.map (matrixUnitaryConjugation (U l)) + M.map (matrixUnitaryConjugation (U l)⁻¹))) i j =
        ∑ l ∈ s, (matrixUnitaryConjugation (U l) (M i j) + matrixUnitaryConjugation (U l)⁻¹ (M i j)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact congrArg (_ + ·) ih
    rw [hsum univ, matrixLazyMarkov_apply, Complex.coe_smul, Complex.coe_smul]
  rw [he]
  apply add_nonneg
  · exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hM
  · apply smul_nonneg (lazyMarkovWeight_nonneg h)
    exact Finset.sum_nonneg fun j _ =>
      add_nonneg (matrixUnitaryConjugation_amplification_nonneg (U j) k M hM)
        (matrixUnitaryConjugation_amplification_nonneg (U j)⁻¹ k M hM)

open scoped MIPStar.Connes.AltPort.CPCompat in
noncomputable def matrixMarkovPowerCP (U : Fin h → UnitaryMatrix d) (n : Nat) :
    CMatrix d →CP CMatrix d where
  toLinearMap := matrixLazyMarkov U ^ n
  map_cstarMatrix_nonneg' k M hM := by
    induction n with
    | zero => exact hM
    | succ n ih =>
      have he : M.map (matrixLazyMarkov U ^ (n + 1)) =
          (M.map (matrixLazyMarkov U ^ n)).map (matrixLazyMarkov U) := by
        ext i j; simp [pow_succ', Module.End.mul_apply]
      rw [he]
      exact matrixLazyMarkov_amplification_nonneg U k _ ih

open scoped MIPStar.Connes.AltPort.CPCompat in
@[simp] theorem matrixMarkovPowerCP_toLinearMap (U : Fin h → UnitaryMatrix d) (n : Nat) :
    (matrixMarkovPowerCP U n).toLinearMap = matrixLazyMarkov U ^ n := rfl

/-! ## Finite UCP Heat Bounds & Weak-Gap Exponential Decay -/

theorem finiteUCP_matrixPower_energy_bound [NeZero d] [NeZero h] (n : ℕ) (X : CMatrix d) :
    (n : ℝ) * matrixCoordinateEnergy U ((matrixLazyMarkov U ^ n) X) ≤ hsNorm X ^ 2 := by
  let T := lazyHilbertAverage (fun j => matrixConjugationHilbertEquiv (U j))
  have hT0 : 0 ≤ T := lazyHilbertAverage_nonneg _
  have hT1 : T ≤ 1 := lazyHilbertAverage_le_one _
  have h1 : matrixCoordinateEnergy U ((matrixLazyMarkov U ^ n) X) =
      (inner ℂ ((T ^ n) (finiteMatrixHilbertEquiv d X))
        ((1 - T) ((T ^ n) (finiteMatrixHilbertEquiv d X)))).re := by
    rw [← matrixLazyMarkov_pow_hilbert, ← matrixLazyMarkov_energy]
    have hsub : (1 - T) (finiteMatrixHilbertEquiv d ((matrixLazyMarkov U ^ n) X)) =
        finiteMatrixHilbertEquiv d ((matrixLazyMarkov U ^ n) X - matrixLazyMarkov U ((matrixLazyMarkov U ^ n) X)) := by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, ← matrixLazyMarkov_hilbert, map_sub]
    rw [hsub, finiteMatrixHilbert_inner]
  rw [h1, finitePositivePower_energy_pairing T hT0 n]
  have hant := finitePositivePower_complement_antitone T hT0 hT1 (Nat.le_mul_of_pos_left n (by norm_num : 0 < 2))
  have hgeo := finitePositivePower_geometric_bound T hT0 hT1 n
  have hle1 : n • (T ^ (2 * n) * (1 - T)) ≤ 1 := by
    have hTn0 : 0 ≤ T ^ n := positive_pow_nonneg T hT0 n
    exact (nsmul_le_nsmul_right hant n).trans (hgeo.trans (sub_le_self 1 hTn0))
  have hop := operator_re_inner_mono hle1 (finiteMatrixHilbertEquiv d X)
  have hns : (n • (T ^ (2 * n) * (1 - T))) (finiteMatrixHilbertEquiv d X) =
      ((n : ℝ) : ℂ) • ((T ^ (2 * n) * (1 - T)) (finiteMatrixHilbertEquiv d X)) := by
    rw [ContinuousLinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℂ, Complex.ofReal_natCast]
  have hself : (inner ℂ (finiteMatrixHilbertEquiv d X) (finiteMatrixHilbertEquiv d X)).re = hsNorm X ^ 2 := by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) (finiteMatrixHilbertEquiv d X)
    rwa [RCLike.re_to_complex, finiteMatrixHilbert_norm] at this
  rw [hns, inner_smul_right, Complex.re_ofReal_mul, ContinuousLinearMap.one_apply, hself] at hop
  exact hop

theorem finiteUCP_matrixPower_displacement [NeZero d] [NeZero h] (n : ℕ) (X : CMatrix d) :
    hsNorm (X - (matrixLazyMarkov U ^ n) X) ≤ (n : ℝ) * Real.sqrt (matrixCoordinateEnergy U X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : X - (matrixLazyMarkov U ^ (n + 1)) X =
        (X - (matrixLazyMarkov U ^ n) X) +
        (matrixLazyMarkov U ^ n) (X - matrixLazyMarkov U X) := by
      rw [map_sub, pow_succ, Module.End.mul_apply]; abel
    have hstep : hsNorm ((matrixLazyMarkov U ^ n) (X - matrixLazyMarkov U X)) ≤
        Real.sqrt (matrixCoordinateEnergy U X) := by
      calc hsNorm ((matrixLazyMarkov U ^ n) (X - matrixLazyMarkov U X))
          ≤ hsNorm (X - matrixLazyMarkov U X) := matrixLazyMarkov_pow_hsNorm_le U n _
        _ ≤ Real.sqrt (matrixCoordinateEnergy U X) := by
            apply Real.le_sqrt_of_sq_le
            rw [← matrixLazyMarkov_energy]
            exact matrixLazyMarkov_defect_norm_sq_le U X
    calc hsNorm (X - (matrixLazyMarkov U ^ (n + 1)) X)
        ≤ hsNorm (X - (matrixLazyMarkov U ^ n) X) +
          hsNorm ((matrixLazyMarkov U ^ n) (X - matrixLazyMarkov U X)) := by
          rw [hsplit]; exact hsNorm_add_le _ _
      _ ≤ (n : ℝ) * Real.sqrt (matrixCoordinateEnergy U X) +
          Real.sqrt (matrixCoordinateEnergy U X) := add_le_add ih hstep
      _ = ((n + 1 : ℕ) : ℝ) * Real.sqrt (matrixCoordinateEnergy U X) := by push_cast; ring

def FiniteMatrixWeakGap (U : Fin h → UnitaryMatrix d) (lam ε : ℝ) : Prop :=
  ∀ X, matrixOpNorm X ≤ 1 → lam * matrixCoordinateEnergy U X ≤
    hsNorm (X - matrixLazyMarkov U X) ^ 2 + ε

theorem finiteUCP_matrix_energy_drop [NeZero d] [NeZero h] (X : CMatrix d) :
    matrixCoordinateEnergy U (matrixLazyMarkov U X) ≤
      matrixCoordinateEnergy U X - hsNorm (X - matrixLazyMarkov U X) ^ 2 := by
  let T := lazyHilbertAverage (fun j => matrixConjugationHilbertEquiv (U j))
  have hh := finitePositivePower_energy_drop T (lazyHilbertAverage_nonneg _)
    (lazyHilbertAverage_le_one _) (finiteMatrixHilbertEquiv d X)
  have h1 : (inner ℂ (T (finiteMatrixHilbertEquiv d X))
      ((1 - T) (T (finiteMatrixHilbertEquiv d X)))).re =
      matrixCoordinateEnergy U (matrixLazyMarkov U X) := by
    rw [← matrixLazyMarkov_hilbert, ← matrixLazyMarkov_energy]
    have hsub : (1 - T) (finiteMatrixHilbertEquiv d (matrixLazyMarkov U X)) =
        finiteMatrixHilbertEquiv d (matrixLazyMarkov U X - matrixLazyMarkov U (matrixLazyMarkov U X)) := by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, ← matrixLazyMarkov_hilbert, map_sub]
    rw [hsub, finiteMatrixHilbert_inner]
  have h2 : (inner ℂ (finiteMatrixHilbertEquiv d X) ((1 - T) (finiteMatrixHilbertEquiv d X))).re =
      matrixCoordinateEnergy U X := by
    rw [← matrixLazyMarkov_energy]
    have hsub : (1 - T) (finiteMatrixHilbertEquiv d X) =
        finiteMatrixHilbertEquiv d (X - matrixLazyMarkov U X) := by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, ← matrixLazyMarkov_hilbert, map_sub]
    rw [hsub, finiteMatrixHilbert_inner]
  have h3 : ‖(1 - T) (finiteMatrixHilbertEquiv d X)‖ = hsNorm (X - matrixLazyMarkov U X) := by
    have hsub : (1 - T) (finiteMatrixHilbertEquiv d X) =
        finiteMatrixHilbertEquiv d (X - matrixLazyMarkov U X) := by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, ← matrixLazyMarkov_hilbert, map_sub]
    rw [hsub, finiteMatrixHilbert_norm]
  rw [h1, h2, h3] at hh
  exact hh

theorem finiteUCP_weakGap_uniform_energy_exp [NeZero d] [NeZero h] {lam ε : ℝ}
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hε : 0 ≤ ε)
    (hgap : FiniteMatrixWeakGap U lam ε) (n : ℕ) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    matrixCoordinateEnergy U ((matrixLazyMarkov U ^ n) X) ≤
      Real.exp (-(n : ℝ) * lam) + ε / lam := by
  have hrec : ∀ k : ℕ, matrixCoordinateEnergy U ((matrixLazyMarkov U ^ k) X) ≤
      (1 - lam) ^ k * matrixCoordinateEnergy U X + ε / lam := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Module.End.one_apply, one_mul]
      exact le_add_of_nonneg_right (div_nonneg hε hlam.le)
    | succ k ih =>
      set Y := (matrixLazyMarkov U ^ k) X
      have hYop : matrixOpNorm Y ≤ 1 := (matrixLazyMarkov_pow_matrixOpNorm_le U k X).trans hX
      have hdrop := finiteUCP_matrix_energy_drop U Y
      have hwg := hgap Y hYop
      have hstep : matrixCoordinateEnergy U (matrixLazyMarkov U Y) ≤
          (1 - lam) * matrixCoordinateEnergy U Y + ε := by linarith
      rw [pow_succ', Module.End.mul_apply]
      have h1mlam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
      calc matrixCoordinateEnergy U (matrixLazyMarkov U Y)
          ≤ (1 - lam) * ((1 - lam) ^ k * matrixCoordinateEnergy U X + ε / lam) + ε := by
            have := mul_le_mul_of_nonneg_left ih h1mlam; linarith
        _ = (1 - lam) ^ (k + 1) * matrixCoordinateEnergy U X + ε / lam := by
            rw [pow_succ']
            field_simp [hlam.ne']
            ring
  have hE0 : matrixCoordinateEnergy U X ≤ 1 := by
    calc matrixCoordinateEnergy U X
        ≤ hsNorm X ^ 2 := matrixCoordinateEnergy_le_hsNorm_sq U X
      _ ≤ matrixOpNorm X ^ 2 := pow_le_pow_left₀ (hsNorm_nonneg X) (hsNorm_le_matrixOpNorm X) 2
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (matrixOpNorm_nonneg X) hX 2
      _ = 1 := one_pow 2
  have hexp1 : 1 - lam ≤ Real.exp (-lam) := by linarith [Real.add_one_le_exp (-lam)]
  have hexpn : (1 - lam) ^ n ≤ Real.exp (-(n : ℝ) * lam) := by
    calc (1 - lam) ^ n
        ≤ (Real.exp (-lam)) ^ n := pow_le_pow_left₀ (sub_nonneg.mpr hlam1) hexp1 n
      _ = Real.exp ((n : ℝ) * (-lam)) := (Real.exp_nat_mul (-lam) n).symm
      _ = Real.exp (-(n : ℝ) * lam) := by ring_nf
  calc matrixCoordinateEnergy U ((matrixLazyMarkov U ^ n) X)
      ≤ (1 - lam) ^ n * matrixCoordinateEnergy U X + ε / lam := hrec n
    _ ≤ (1 - lam) ^ n * 1 + ε / lam := by
        gcongr; exact pow_nonneg (sub_nonneg.mpr hlam1) n
    _ = (1 - lam) ^ n + ε / lam := by rw [mul_one]
    _ ≤ Real.exp (-(n : ℝ) * lam) + ε / lam := by linarith

end LazyMatrix

/-! ## Intertwining Energy -/

section Intertwining
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def matrixIntertwiningEnergy {h : Nat} [DecidableEq ι] [DecidableEq κ] (r : Nat)
    (U : Fin h → Matrix.unitaryGroup κ ℂ) (V : Fin h → Matrix.unitaryGroup ι ℂ)
    (X : Matrix ι κ ℂ) : ℝ :=
  lazyMarkovWeight h * ∑ j, rectHSNorm r ((V j).val * X - X * (U j).val) ^ 2

theorem matrixIntertwiningEnergy_nonneg {h : Nat} [DecidableEq ι] [DecidableEq κ] (r : Nat)
    (U : Fin h → Matrix.unitaryGroup κ ℂ) (V : Fin h → Matrix.unitaryGroup ι ℂ)
    (X : Matrix ι κ ℂ) : 0 ≤ matrixIntertwiningEnergy r U V X :=
  mul_nonneg (lazyMarkovWeight_nonneg h) (sum_nonneg fun _ _ => sq_nonneg _)

theorem matrixIntertwiningEnergy_eq_coordinate {d h : Nat}
    (U : Fin h → UnitaryMatrix d) (X : CMatrix d) :
    matrixIntertwiningEnergy d U U X = matrixCoordinateEnergy U X := rfl

theorem rectHSNorm_sub_le (r : Nat) (X Y : Matrix ι κ ℂ) :
    rectHSNorm r (X - Y) ≤ rectHSNorm r X + rectHSNorm r Y := by
  simpa only [sub_eq_add_neg, rectHSNorm_neg] using rectHSNorm_add_le r X (-Y)

theorem matrixIntertwiningEnergy_perturb_le {h : Nat} [NeZero h] [DecidableEq ι] [DecidableEq κ]
    (r : Nat) (U : Fin h → Matrix.unitaryGroup κ ℂ) (V : Fin h → Matrix.unitaryGroup ι ℂ)
    (X Y : Matrix ι κ ℂ) :
    matrixIntertwiningEnergy r U V X ≤
      2 * matrixIntertwiningEnergy r U V Y + 2 * rectHSNorm r (X - Y) ^ 2 := by
  have hterm : ∀ j : Fin h,
      rectHSNorm r ((V j).val * X - X * (U j).val) ^ 2 ≤
        2 * rectHSNorm r ((V j).val * Y - Y * (U j).val) ^ 2 +
        8 * rectHSNorm r (X - Y) ^ 2 := by
    intro j
    have hsplit : (V j).val * X - X * (U j).val =
        ((V j).val * Y - Y * (U j).val) + ((V j).val * (X - Y) - (X - Y) * (U j).val) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    have h1 := rectHSNorm_add_sq_le r ((V j).val * Y - Y * (U j).val)
      ((V j).val * (X - Y) - (X - Y) * (U j).val)
    have h2 := rectHSNorm_sub_sq_le r ((V j).val * (X - Y)) ((X - Y) * (U j).val)
    rw [rectHSNorm_unitary_mul, rectHSNorm_mul_unitary] at h2
    rw [hsplit]
    linarith
  have hsum := sum_le_sum fun j (_ : j ∈ univ) => hterm j
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hw := mul_le_mul_of_nonneg_left hsum (lazyMarkovWeight_nonneg h)
  rw [matrixIntertwiningEnergy, matrixIntertwiningEnergy]
  have hcard := lazyMarkovWeight_mul_card h
  nlinarith

theorem matrixIntertwiningEnergy_mul_le {h : Nat} [DecidableEq ι] [DecidableEq κ]
    (r : Nat) (U : Fin h → Matrix.unitaryGroup κ ℂ) (V : Fin h → Matrix.unitaryGroup ι ℂ)
    (X : Matrix ι κ ℂ) {A : Matrix κ κ ℂ} (hA : ∀ j, Commute A (U j).val) :
    open scoped Matrix.Norms.L2Operator in
    matrixIntertwiningEnergy r U V (X * A) ≤ ‖A‖ ^ 2 * matrixIntertwiningEnergy r U V X := by
  open scoped Matrix.Norms.L2Operator in
  rw [matrixIntertwiningEnergy, matrixIntertwiningEnergy]
  have hterm : ∀ j : Fin h,
      rectHSNorm r ((V j).val * (X * A) - (X * A) * (U j).val) ^ 2 ≤
        ‖A‖ ^ 2 * rectHSNorm r ((V j).val * X - X * (U j).val) ^ 2 := by
    intro j
    have he : (V j).val * (X * A) - (X * A) * (U j).val =
        ((V j).val * X - X * (U j).val) * A := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, (hA j).eq, Matrix.mul_assoc]
    rw [he, ← mul_pow, mul_comm ‖A‖]
    exact pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (rectHSNorm_mul_le_right r _ A) 2
  have hsum : (∑ j, rectHSNorm r ((V j).val * (X * A) - (X * A) * (U j).val) ^ 2) ≤
      ‖A‖ ^ 2 * ∑ j, rectHSNorm r ((V j).val * X - X * (U j).val) ^ 2 := by
    rw [Finset.mul_sum]; exact sum_le_sum fun j _ => hterm j
  have hw := mul_le_mul_of_nonneg_left hsum (lazyMarkovWeight_nonneg h)
  linarith

end Intertwining

/-! ## CP Map Schwarz, Matrix UCP Bounds, Random Sign Sums, Defect Control, & Unitary Double -/

section CPAndSigns

private theorem cstarMatrix_diag_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {ι : Type*} [Fintype ι] (M : CStarMatrix ι ι A) (hM : 0 ≤ M) (i : ι) : 0 ≤ M i i := by
  rw [StarOrderedRing.nonneg_iff] at hM
  refine AddSubmonoid.closure_induction (fun X hX => ?_) le_rfl
    (fun _ _ _ _ hX hY => add_nonneg hX hY) hM
  obtain ⟨V, rfl⟩ := hX
  change 0 ≤ ∑ j, star (V j i) * V j i
  exact Finset.sum_nonneg fun j _ => star_mul_self_nonneg (V j i)

private theorem cstarMatrix_gram2_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (x : A) : 0 ≤ CStarMatrix.ofMatrix !![(1 : A), x; star x, star x * x] := by
  let V : CStarMatrix (Fin 2) (Fin 2) A := CStarMatrix.ofMatrix !![(1 : A), x; 0, 0]
  have he : star V * V = CStarMatrix.ofMatrix !![(1 : A), x; star x, star x * x] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, CStarMatrix.mul_apply, CStarMatrix.star_eq_conjTranspose, Fin.sum_univ_two]
  rw [← he]; exact star_mul_self_nonneg V

theorem completelyPositiveMap_star {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    (F : A →CP B) (x : A) : F (star x) = star (F x) := by
  have hp := F.map_cstarMatrix_nonneg _ (cstarMatrix_gram2_nonneg x)
  have he := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) B => M 1 0) hp.isSelfAdjoint.star_eq
  simpa [CStarMatrix.star_eq_conjTranspose] using he.symm

theorem completelyPositiveMap_schwarz {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    (F : A →CP B) (hF : F 1 = 1) (x : A) : star (F x) * F x ≤ F (star x * x) := by
  let G : CStarMatrix (Fin 2) (Fin 2) A := CStarMatrix.ofMatrix !![(1 : A), x; star x, star x * x]
  let V : CStarMatrix (Fin 2) (Fin 2) B := CStarMatrix.ofMatrix !![-F x, 0; (1 : B), 0]
  have hp : 0 ≤ star V * (G.map F) * V :=
    star_left_conjugate_nonneg (F.map_cstarMatrix_nonneg G (cstarMatrix_gram2_nonneg x)) V
  have he : (star V * (G.map F) * V) 0 0 = F (star x * x) - star (F x) * F x := by
    simp [V, G, CStarMatrix.mul_apply, CStarMatrix.star_eq_conjTranspose,
      Fin.sum_univ_two, hF, completelyPositiveMap_star]
    abel
  have hn := cstarMatrix_diag_nonneg _ hp 0
  rw [he] at hn
  exact sub_nonneg.mp hn

theorem completelyPositiveMap_norm_le {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    (F : A →CP B) (hF : F 1 = 1) (x : A) : ‖F x‖ ≤ ‖x‖ := by
  have hc : F (algebraMap ℝ A (‖x‖ ^ 2)) = algebraMap ℝ B (‖x‖ ^ 2) := by
    simp only [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, map_smul, hF]
  have ho := OrderHomClass.mono F (CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := x))
  rw [hc] at ho
  have hn := (CStarAlgebra.norm_le_iff_le_algebraMap (star (F x) * F x)
    (sq_nonneg ‖x‖) (star_mul_self_nonneg (F x))).mpr ((completelyPositiveMap_schwarz F hF x).trans ho)
  rw [CStarRing.norm_star_mul_self, ← sq] at hn
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn

section MatrixUCP
open scoped MIPStar.Connes.AltPort.CPCompat Matrix.Norms.L2Operator
variable {d : Nat}

theorem hsNorm_mul_star_eq_star_mul (X : CMatrix d) : hsNorm (X * star X) = hsNorm (star X * X) := by
  have hsq : hsNorm (X * star X) ^ 2 = hsNorm (star X * X) ^ 2 := by
    have h1 := normalizedTrace_gram (X * star X)
    have h2 := normalizedTrace_gram (star X * X)
    have heq : normalizedTrace (star (X * star X) * (X * star X)) =
        normalizedTrace (star (star X * X) * (star X * X)) := by
      rw [star_mul, star_mul, star_star, mul_assoc X, normalizedTrace_mul_comm X]
      simp only [mul_assoc]
    rw [heq, h2] at h1
    exact_mod_cast h1.symm
  nlinarith [hsNorm_nonneg (X * star X), hsNorm_nonneg (star X * X)]

noncomputable def matrixMapHilbert [NeZero d] (F : CMatrix d →ₗ[ℂ] CMatrix d) :
    FiniteMatrixHilbert d →L[ℂ] FiniteMatrixHilbert d :=
  ((finiteMatrixHilbertEquiv d).toLinearMap.comp
    (F.comp (finiteMatrixHilbertEquiv d).symm.toLinearMap)).toContinuousLinearMap

@[simp] theorem matrixMapHilbert_apply [NeZero d] (F : CMatrix d →ₗ[ℂ] CMatrix d) (X : CMatrix d) :
    matrixMapHilbert F (finiteMatrixHilbertEquiv d X) = finiteMatrixHilbertEquiv d (F X) := rfl

theorem matrixMapHilbert_isSymmetric [NeZero d] (F : CMatrix d →ₗ[ℂ] CMatrix d)
    (hF : ∀ X Y, normalizedTrace (star (F X) * Y) = normalizedTrace (star X * F Y)) :
    (matrixMapHilbert F).IsSymmetric := by
  intro x y
  obtain ⟨X, rfl⟩ := (finiteMatrixHilbertEquiv d).surjective x
  obtain ⟨Y, rfl⟩ := (finiteMatrixHilbertEquiv d).surjective y
  simpa only [matrixMapHilbert_apply, finiteMatrixHilbert_inner] using hF X Y

theorem matrixUCP_hsNorm_le (F : CMatrix d →CP CMatrix d) (hF : F 1 = 1)
    (htrace : ∀ X, normalizedTrace (F X) = normalizedTrace X) (X : CMatrix d) :
    hsNorm (F X) ≤ hsNorm X := by
  have hsq : hsNorm (F X) ^ 2 ≤ hsNorm X ^ 2 := by
    have hle := normalizedTrace_re_mono (completelyPositiveMap_schwarz F hF X)
    rw [htrace, normalizedTrace_gram, normalizedTrace_gram, Complex.ofReal_re, Complex.ofReal_re] at hle
    exact hle
  nlinarith [hsNorm_nonneg (F X), hsNorm_nonneg X]

theorem matrixUCP_real_eigenvalue_abs_le_one [NeZero d] (F : CMatrix d →CP CMatrix d)
    (hF : F 1 = 1) (htrace : ∀ X, normalizedTrace (F X) = normalizedTrace X)
    (lam : ℝ) (X : CMatrix d) (hX : X ≠ 0) (heigen : F X = (lam : ℂ) • X) : |lam| ≤ 1 := by
  have hle := matrixUCP_hsNorm_le F hF htrace X
  rw [heigen, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs] at hle
  have hpos : 0 < hsNorm X := lt_of_le_of_ne (hsNorm_nonneg X) (Ne.symm (by simpa using hX))
  nlinarith

end MatrixUCP

section SignSumsAndDefect
variable {d h : Nat}

theorem projection_norm_le_one {P : CMatrix d} (hP : IsStarProjection P) :
    open scoped Matrix.Norms.L2Operator in ‖P‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  have h : ‖P‖ ^ 2 = ‖P‖ := by
    have := CStarRing.norm_star_mul_self (x := P)
    rw [hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq, ← sq] at this
    exact this.symm
  nlinarith [norm_nonneg P]

theorem matrixOrthogonalSum_projection {ι : Type*} [Fintype ι] (P : ι → CMatrix d)
    (hP : ∀ i, IsStarProjection (P i)) (horth : Pairwise (fun i j => P i * P j = 0)) :
    IsStarProjection (∑ i, P i) := by
  classical
  refine ⟨?_, ?_⟩
  · show (∑ i, P i) * (∑ j, P j) = ∑ i, P i
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact (hP i).isIdempotentElem.eq
    · intro j _ hji; exact horth hji.symm
    · intro hi; exact absurd (mem_univ i) hi
  · show star (∑ i, P i) = ∑ i, P i
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => (hP i).isSelfAdjoint.star_eq

theorem matrixSignSum_matrixOpNorm_le_one {ι : Type*} [Fintype ι] (P : ι → CMatrix d)
    (hP : ∀ i, IsStarProjection (P i)) (horth : Pairwise (fun i j => P i * P j = 0))
    (ε : ι → Bool) : matrixOpNorm (finiteSignSum P ε) ≤ 1 := by
  classical
  open scoped Matrix.Norms.L2Operator in
  have hsa : IsSelfAdjoint (finiteSignSum P ε) := by
    show star (finiteSignSum P ε) = finiteSignSum P ε
    simp only [finiteSignSum, star_sum, star_smul, star_trivial, (hP _).isSelfAdjoint.star_eq]
  have hsq : finiteSignSum P ε * finiteSignSum P ε = ∑ i, P i := by
    simp only [finiteSignSum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [smul_smul, ← sq, finiteSign_sq, one_smul, (hP i).isIdempotentElem.eq]
    · intro j _ hji; rw [horth hji, smul_zero]
    · intro hi; exact absurd (mem_univ i) hi
  have hnorm_sq : ‖finiteSignSum P ε‖ ^ 2 ≤ 1 := by
    have := CStarRing.norm_star_mul_self (x := finiteSignSum P ε)
    rw [hsa.star_eq, hsq, ← sq] at this
    rw [← this]
    exact projection_norm_le_one (matrixOrthogonalSum_projection P hP horth)
  change ‖finiteSignSum P ε‖ ≤ 1
  nlinarith [norm_nonneg (finiteSignSum P ε)]

theorem matrixSignSum_expect_hsNorm_sq [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → CMatrix d) :
    (𝔼 ε : ι → Bool, hsNorm (finiteSignSum X ε) ^ 2) = ∑ i, hsNorm (X i) ^ 2 := by
  have he := finiteSignSum_expect_norm_sq (fun i => finiteMatrixHilbertEquiv d (X i))
  have hmap : ∀ ε : ι → Bool,
      finiteSignSum (fun i => finiteMatrixHilbertEquiv d (X i)) ε =
        finiteMatrixHilbertEquiv d (finiteSignSum X ε) := fun ε =>
    (finiteSignSum_map ((finiteMatrixHilbertEquiv d).toLinearMap.restrictScalars ℝ) X ε).symm
  have hnorm : ∀ ε : ι → Bool,
      ‖finiteSignSum (fun i => finiteMatrixHilbertEquiv d (X i)) ε‖ ^ 2 =
        hsNorm (finiteSignSum X ε) ^ 2 := fun ε => by
    rw [hmap ε, finiteMatrixHilbert_norm]
  simp_rw [hnorm, finiteMatrixHilbert_norm] at he
  exact he

theorem matrixSignSum_expect_energy [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Fin h → UnitaryMatrix d) (X : ι → CMatrix d) :
    (𝔼 ε : ι → Bool, matrixCoordinateEnergy U (finiteSignSum X ε)) =
      ∑ i, matrixCoordinateEnergy U (X i) := by
  have hcomm : ∀ (V : CMatrix d) (ε : ι → Bool),
      V * finiteSignSum X ε - finiteSignSum X ε * V =
        finiteSignSum (fun i => V * X i - X i * V) ε := fun V ε => by
    simp only [finiteSignSum, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_sub_distrib, ← smul_sub]
  simp only [matrixCoordinateEnergy, hcomm]
  rw [show (𝔼 ε : ι → Bool, lazyMarkovWeight h * ∑ j, hsNorm (finiteSignSum (fun i => (U j).val * X i - X i * (U j).val) ε) ^ 2) =
      lazyMarkovWeight h • 𝔼 ε : ι → Bool, ∑ j, hsNorm (finiteSignSum (fun i => (U j).val * X i - X i * (U j).val) ε) ^ 2 by
    simp_rw [← smul_eq_mul]; rw [← Finset.smul_expect]]
  rw [smul_eq_mul, expect_sum_comm]
  simp_rw [matrixSignSum_expect_hsNorm_sq]
  rw [Finset.sum_comm, Finset.mul_sum]

theorem matrixSignSum_expect_map_energy [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Fin h → UnitaryMatrix d) (T : CMatrix d →ₗ[ℂ] CMatrix d) (X : ι → CMatrix d) :
    (𝔼 ε : ι → Bool, matrixCoordinateEnergy U (T (finiteSignSum X ε))) =
      ∑ i, matrixCoordinateEnergy U (T (X i)) := by
  have hmap : ∀ ε : ι → Bool, T (finiteSignSum X ε) = finiteSignSum (fun i => T (X i)) ε :=
    fun ε => finiteSignSum_map (T.restrictScalars ℝ) X ε
  simp_rw [hmap]
  exact matrixSignSum_expect_energy U (fun i => T (X i))

theorem matrixSignSum_expect_defect_sq [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : CMatrix d →ₗ[ℂ] CMatrix d) (X : ι → CMatrix d) :
    (𝔼 ε : ι → Bool, hsNorm (finiteSignSum X ε - T (finiteSignSum X ε)) ^ 2) =
      ∑ i, hsNorm (X i - T (X i)) ^ 2 := by
  have hmap : ∀ ε : ι → Bool,
      finiteSignSum X ε - T (finiteSignSum X ε) = finiteSignSum (fun i => X i - T (X i)) ε :=
    fun ε => by
      have hT : T (finiteSignSum X ε) = finiteSignSum (fun i => T (X i)) ε :=
        finiteSignSum_map (T.restrictScalars ℝ) X ε
      rw [hT]
      simp [finiteSignSum, Finset.sum_sub_distrib, smul_sub]
  simp_rw [hmap]
  exact matrixSignSum_expect_hsNorm_sq (fun i => X i - T (X i))

structure FiniteUCPDefectControl (U : Fin h → UnitaryMatrix d)
    (Φ : CMatrix d →ₗ[ℂ] CMatrix d) (κ β : ℝ) : Prop where
  beta_nonneg : 0 ≤ β
  distance : ∀ X, matrixOpNorm X ≤ 1 → hsNorm (X - Φ X) ≤
    (Real.sqrt κ)⁻¹ * Real.sqrt (matrixCoordinateEnergy U X) + β
  energy : ∀ X, matrixOpNorm X ≤ 1 → Real.sqrt (matrixCoordinateEnergy U (Φ X)) ≤ β

def FiniteUCPDistanceBad (U : Fin h → UnitaryMatrix d)
    (Φ : CMatrix d →ₗ[ℂ] CMatrix d) (κ α : ℝ) (P : CMatrix d) : Prop :=
  IsStarProjection P ∧ P ≠ 0 ∧ α * (normalizedTrace P).re ≤ matrixCoordinateEnergy U P ∧
    2 * (Real.sqrt κ)⁻¹ * Real.sqrt (matrixCoordinateEnergy U P) < hsNorm (P - Φ P)

def FiniteUCPEnergyBad (U : Fin h → UnitaryMatrix d)
    (Φ : CMatrix d →ₗ[ℂ] CMatrix d) (α : ℝ) (P : CMatrix d) : Prop :=
  IsStarProjection P ∧ P ≠ 0 ∧ α ^ 2 * (normalizedTrace P).re / 36 <
    matrixCoordinateEnergy U (Φ P)

theorem finiteUCPDistanceBad_family_trace_bound [NeZero d] {ι : Type*} [Fintype ι]
    (U : Fin h → UnitaryMatrix d) (Φ : CMatrix d →ₗ[ℂ] CMatrix d) (κ α β : ℝ)
    (hκ : 0 < κ) (hα : 0 < α) (hcontrol : FiniteUCPDefectControl U Φ κ β)
    (P : ι → CMatrix d) (hbad : ∀ i, FiniteUCPDistanceBad U Φ κ α (P i))
    (horth : Pairwise (fun i j => P i * P j = 0)) :
    (∑ i, (normalizedTrace (P i)).re) ≤ κ * β ^ 2 / α := by
  classical
  have hP : ∀ i, IsStarProjection (P i) := fun i => (hbad i).1
  have hrms := sqrt_expect_sq_le_of_pointwise
    (fun ε : ι → Bool => hsNorm (finiteSignSum P ε - Φ (finiteSignSum P ε)))
    (fun ε : ι → Bool => Real.sqrt (matrixCoordinateEnergy U (finiteSignSum P ε)))
    (Real.sqrt κ)⁻¹ β
    (fun _ => hsNorm_nonneg _)
    (fun _ => Real.sqrt_nonneg _)
    (by positivity) hcontrol.beta_nonneg
    (fun ε => hcontrol.distance _ (matrixSignSum_matrixOpNorm_le_one P hP horth ε))
  have hE1 : (𝔼 ε : ι → Bool, hsNorm (finiteSignSum P ε - Φ (finiteSignSum P ε)) ^ 2) =
      ∑ i, hsNorm (P i - Φ (P i)) ^ 2 := matrixSignSum_expect_defect_sq Φ P
  have hE2 : (𝔼 ε : ι → Bool, Real.sqrt (matrixCoordinateEnergy U (finiteSignSum P ε)) ^ 2) =
      ∑ i, matrixCoordinateEnergy U (P i) := by
    simp_rw [Real.sq_sqrt (matrixCoordinateEnergy_nonneg _ _)]
    exact matrixSignSum_expect_energy U P
  rw [hE1, hE2] at hrms
  have hlow : ∑ i, 4 * κ⁻¹ * matrixCoordinateEnergy U (P i) ≤ ∑ i, hsNorm (P i - Φ (P i)) ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    have hbi := (hbad i).2.2.2
    have hsq := pow_le_pow_left₀ (by positivity) hbi.le 2
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hκ.le,
      Real.sq_sqrt (matrixCoordinateEnergy_nonneg _ _)] at hsq
    linarith
  rw [← Finset.mul_sum] at hlow
  have hS0 : 0 ≤ ∑ i, matrixCoordinateEnergy U (P i) :=
    sum_nonneg fun i _ => matrixCoordinateEnergy_nonneg _ _
  have hlow_sqrt : 2 * (Real.sqrt κ)⁻¹ * Real.sqrt (∑ i, matrixCoordinateEnergy U (P i)) ≤
      Real.sqrt (∑ i, hsNorm (P i - Φ (P i)) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hκ.le, Real.sq_sqrt hS0]
    linarith
  have hE_le : Real.sqrt (∑ i, matrixCoordinateEnergy U (P i)) ≤ Real.sqrt κ * β := by
    have hdiff : (Real.sqrt κ)⁻¹ * Real.sqrt (∑ i, matrixCoordinateEnergy U (P i)) ≤ β := by linarith
    have hkpos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
    rwa [inv_mul_le_iff₀ hkpos] at hdiff
  have hsumE : ∑ i, matrixCoordinateEnergy U (P i) ≤ κ * β ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hE_le 2
    rw [Real.sq_sqrt hS0, mul_pow, Real.sq_sqrt hκ.le] at hsq
    exact hsq
  have htr : α * ∑ i, (normalizedTrace (P i)).re ≤ ∑ i, matrixCoordinateEnergy U (P i) := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => (hbad i).2.2.1
  exact (le_div_iff₀ hα).mpr (by linarith)

theorem finiteUCPEnergyBad_family_trace_bound [NeZero d] {ι : Type*} [Fintype ι]
    (U : Fin h → UnitaryMatrix d) (Φ : CMatrix d →ₗ[ℂ] CMatrix d) (κ α β : ℝ)
    (hα : 0 < α) (hcontrol : FiniteUCPDefectControl U Φ κ β)
    (P : ι → CMatrix d) (hbad : ∀ i, FiniteUCPEnergyBad U Φ α (P i))
    (horth : Pairwise (fun i j => P i * P j = 0)) :
    (∑ i, (normalizedTrace (P i)).re) ≤ 36 * β ^ 2 / α ^ 2 := by
  classical
  have hP : ∀ i, IsStarProjection (P i) := fun i => (hbad i).1
  have havg : ∑ i, matrixCoordinateEnergy U (Φ (P i)) ≤ β ^ 2 := by
    rw [← matrixSignSum_expect_map_energy U Φ P]
    calc (𝔼 ε : ι → Bool, matrixCoordinateEnergy U (Φ (finiteSignSum P ε)))
        ≤ 𝔼 _ε : ι → Bool, β ^ 2 := by
          refine expect_le_expect fun ε _ => ?_
          have h1 := hcontrol.energy _ (matrixSignSum_matrixOpNorm_le_one P hP horth ε)
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          rwa [Real.sq_sqrt (matrixCoordinateEnergy_nonneg _ _)] at hsq
      _ = β ^ 2 := expect_const Finset.univ_nonempty _
  have hlow : (α ^ 2 / 36) * ∑ i, (normalizedTrace (P i)).re ≤
      ∑ i, matrixCoordinateEnergy U (Φ (P i)) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hbi := (hbad i).2.2
    linarith
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
  rw [le_div_iff₀ hα2]
  linarith

/-! ## Unitary Double -/

noncomputable def matrixUnitaryDouble (V : UnitaryMatrix d) : CMatrix (d + d) :=
  matrixDoubleBlocks d 0 V.val (star V.val) 0

theorem matrixUnitaryDouble_isSelfAdjoint (V : UnitaryMatrix d) :
    IsSelfAdjoint (matrixUnitaryDouble V) := by
  show star (matrixUnitaryDouble V) = matrixUnitaryDouble V
  simp only [matrixUnitaryDouble, matrixDoubleBlocks_star, star_zero, star_star]

theorem matrixUnitaryDouble_mul_self (V : UnitaryMatrix d) :
    matrixUnitaryDouble V * matrixUnitaryDouble V = 1 := by
  rw [matrixUnitaryDouble, matrixDoubleBlocks_mul]
  simp only [zero_mul, mul_zero, zero_add, add_zero, V.prop.1, V.prop.2, matrixDoubleBlocks_one]

theorem hsNorm_unitary_star_commutator (V : UnitaryMatrix d) (X : CMatrix d) :
    hsNorm (star V.val * X - X * star V.val) = hsNorm (V.val * X - X * V.val) := by
  have he : star V.val * (V.val * X - X * V.val) * star V.val = -(star V.val * X - X * star V.val) := by
    calc star V.val * (V.val * X - X * V.val) * star V.val
        = (star V.val * V.val) * X * star V.val - star V.val * X * (V.val * star V.val) := by noncomm_ring
      _ = X * star V.val - star V.val * X := by rw [V.prop.1, V.prop.2, one_mul, mul_one]
      _ = -(star V.val * X - X * star V.val) := by abel
  have hn : hsNorm ((V⁻¹).val * (V.val * X - X * V.val) * (V⁻¹).val) =
      hsNorm (V.val * X - X * V.val) := by
    rw [hsNorm_mul_unitary _ V⁻¹, hsNorm_unitary_mul V⁻¹]
  change hsNorm (star V.val * (V.val * X - X * V.val) * star V.val) = hsNorm (V.val * X - X * V.val) at hn
  rw [he, hsNorm_neg] at hn
  exact hn

end SignSumsAndDefect

end CPAndSigns

end MIPStar.Connes.MatrixKit

namespace MIPStar.Connes.AltPort
export MIPStar.Connes.MatrixKit (
  lazyMarkovWeight lazyMarkovWeight_nonneg lazyMarkovWeight_mul_card
  lazyHilbertAverage lazyHilbertAverage_apply lazyHilbertAverage_isSymmetric
  lazyHilbertAverage_isSelfAdjoint lazyHilbertAverage_energy_identity
  lazyHilbertAverage_nonneg lazyHilbertAverage_le_one lazyHilbertAverage_norm_le_one
  finitePositivePower_energy_pairing finitePositivePower_complement_antitone
  finitePositivePower_geometric_bound finitePositivePower_energy_drop
  commute_unitary_iff_star_left_conjugate commute_unitary_iff_star_right_conjugate
  matrixUnitaryConjugation matrixUnitaryConjugation_apply matrixUnitaryConjugation_one
  matrixUnitaryConjugation_mul matrixUnitaryConjugation_inv matrixUnitaryConjugation_nonneg
  matrixUnitaryConjugation_hsNorm matrixUnitaryConjugation_matrixOpNorm
  matrixUnitaryConjugation_trace matrixUnitaryConjugation_pairing
  matrixUnitaryConjugation_sub_hsNorm matrixConjugationHilbertEquiv
  matrixLazyMarkov matrixLazyMarkov_apply matrixCoordinateEnergy matrixCoordinateEnergy_nonneg
  continuous_hsNorm matrixLazyMarkov_nonneg matrixLazyMarkov_one matrixLazyMarkov_trace
  matrixLazyMarkov_hilbert matrixLazyMarkov_pairing matrixLazyMarkov_energy
  matrixLazyMarkov_hsNorm_le matrixLazyMarkov_matrixOpNorm_le matrixLazyMarkov_defect_norm_sq_le
  matrixLazyMarkov_fixed_iff matrixCoordinateEnergy_le_hsNorm_sq matrixCoordinateEnergy_sqrt_le_hsNorm
  matrixLazyMarkov_pow_hilbert matrixLazyMarkov_pow_hsNorm_le matrixLazyMarkov_pow_matrixOpNorm_le
  matrixLazyMarkov_pow_one matrixLazyMarkov_pow_trace
  matrixUnitaryConjugation_amplification_nonneg matrixLazyMarkov_amplification_nonneg
  matrixMarkovPowerCP matrixMarkovPowerCP_toLinearMap
  finiteUCP_matrixPower_energy_bound finiteUCP_matrixPower_displacement
  FiniteMatrixWeakGap finiteUCP_matrix_energy_drop finiteUCP_weakGap_uniform_energy_exp
  matrixIntertwiningEnergy matrixIntertwiningEnergy_nonneg matrixIntertwiningEnergy_eq_coordinate
  rectHSNorm_sub_le matrixIntertwiningEnergy_perturb_le matrixIntertwiningEnergy_mul_le
  completelyPositiveMap_star completelyPositiveMap_schwarz completelyPositiveMap_norm_le
  hsNorm_mul_star_eq_star_mul matrixMapHilbert matrixMapHilbert_apply matrixMapHilbert_isSymmetric
  matrixUCP_hsNorm_le matrixUCP_real_eigenvalue_abs_le_one
  projection_norm_le_one matrixOrthogonalSum_projection matrixSignSum_matrixOpNorm_le_one
  matrixSignSum_expect_hsNorm_sq matrixSignSum_expect_energy matrixSignSum_expect_map_energy
  matrixSignSum_expect_defect_sq
  FiniteUCPDefectControl FiniteUCPDistanceBad FiniteUCPEnergyBad
  finiteUCPDistanceBad_family_trace_bound finiteUCPEnergyBad_family_trace_bound
  matrixUnitaryDouble matrixUnitaryDouble_isSelfAdjoint matrixUnitaryDouble_mul_self
  hsNorm_unitary_star_commutator
)
end MIPStar.Connes.AltPort
