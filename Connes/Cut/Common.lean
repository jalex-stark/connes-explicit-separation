module

public import Connes.Cut.Count
public import Connes.GyzInterface

@[expose] public section
/-! SQUARES §4, a common cut with a single budget including all names and rows.
The selection argument adapts GYZ, commit
714041680d5a7125d0f475d63241e433fce65713, ThomGame/Analysis/
PositiveThresholdSelection.lean and MatrixCommonSpectralCut.lean.
We keep the sum of the costs and include the case of zero error. -/

namespace MIPStar.Connes.Cut

open ThomGame.Analysis Matrix MeasureTheory Finset
open Set (Ioi)
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d k : ℕ}

/-- Equality in the integrated bound forces equality almost everywhere. -/
theorem low_cut {I J : Type*} [Fintype I] [Fintype J] {A : CMatrix d}
    (hA : IsHermitian A) (ha : rectHSNorm 1 A = 1)
    (U : I → UnitaryMatrix d) (Z : J → CMatrix d) {K : ℝ}
    (h : 2 * (∑ i, rectHSNorm 1 (A * (U i).val - (U i).val * A)) +
      (∑ j, rectHSNorm 1 (Z j * A)^2) ≤ K) :
    ∃ P : CMatrix d, P ≠ 0 ∧ IsStarProjection P ∧
      matrixCutError U Z P ≤ K * rectHSNorm 1 P ^ 2 := by
  have hm : IntegrableOn (fun s => rectHSNorm 1 (matrixSquareSpectralCut A s)^2)
      (Ioi (0 : ℝ)) := by
    simpa only [Matrix.one_mul] using
      matrixSquareSpectralCut_weighted_integrableOn hA (1 : CMatrix d)
  have hf := matrixSquareSpectralCut_error_integrableOn hA U Z
  have hint := matrixSquareSpectralCut_error_integral_le hA U Z
  have hmass := matrixSquareSpectralCut_mass_integral hA
  rw [ha, mul_one] at hint
  rw [ha, one_pow] at hmass
  by_contra hn
  have hp (s : ℝ) :
      K * rectHSNorm 1 (matrixSquareSpectralCut A s)^2 ≤
        matrixCutError U Z (matrixSquareSpectralCut A s) := by
    by_cases hz : matrixSquareSpectralCut A s = 0
    · simpa only [hz, rectHSNorm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using
        matrixCutError_nonneg U Z (matrixSquareSpectralCut A s)
    exact le_of_not_ge fun he => hn ⟨_, hz, matrixSquareSpectralCut_isStarProjection hA s, he⟩
  have hle := integral_mono (hm.const_mul K) hf hp
  have he := (integral_eq_iff_of_ae_le (hm.const_mul K) hf
    (Filter.Eventually.of_forall hp)).mp (le_antisymm hle (by
      rw [integral_const_mul, hmass, mul_one]
      exact hint.trans h))
  have hz : (fun s => rectHSNorm 1 (matrixSquareSpectralCut A s)^2)
      =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
    filter_upwards [he] with s hs
    have hpz : matrixSquareSpectralCut A s = 0 := by
      by_contra hne
      exact hn ⟨_, hne, matrixSquareSpectralCut_isStarProjection hA s, hs.ge⟩
    simp [hpz]
  have hi := integral_congr_ae hz
  simp only [hmass, Pi.zero_apply, integral_zero] at hi
  exact one_ne_zero hi

/-- Passing from T to its left absolute value preserves all residual norms. -/
theorem weighted_norm (T : Matrix (Fin d) (Fin k) ℂ) (Z : CMatrix d) :
    rectHSNorm 1 (Z * matrixRectAbs Tᴴ) = rectHSNorm 1 (Z * T) := by
  have hA := (matrixRectAbs_isHermitian Tᴴ).eq
  have hc : (matrixRectAbs Tᴴ * Zᴴ)ᴴ * (matrixRectAbs Tᴴ * Zᴴ) =
      (Tᴴ * Zᴴ)ᴴ * (Tᴴ * Zᴴ) := by
    rw [conjTranspose_mul, conjTranspose_mul, hA, Matrix.mul_assoc,
      ← Matrix.mul_assoc (matrixRectAbs Tᴴ) (matrixRectAbs Tᴴ),
      matrixRectAbs_mul_self, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [← rectHSNorm_conjTranspose, conjTranspose_mul, hA, rectHSNorm_eq_sqrt_gram, hc,
    ← rectHSNorm_eq_sqrt_gram, ← conjTranspose_mul, rectHSNorm_conjTranspose]

/-- The adjoint of the rectangular intertwining error is converted by both
unitaries, so the mirror need not be self-adjoint. -/
theorem weighted_comm (T : Matrix (Fin d) (Fin k) ℂ)
    (U : UnitaryMatrix d) (V : UnitaryMatrix k) :
    rectHSNorm 1 (matrixRectAbs Tᴴ * U.val - U.val * matrixRectAbs Tᴴ) ≤
      Real.sqrt 2 * rectHSNorm 1 (U.val * T - T * V.val) := by
  have h := rectHSNorm_rectAbs_sub_le 1 (Tᴴ * U.val) (V.val * Tᴴ)
  have ht : V.val * (U.val * T - T * V.val)ᴴ * U.val = V.val * Tᴴ - Tᴴ * U.val := by
    have hu : U.valᴴ * U.val = 1 := U.prop.1
    have hv : V.val * V.valᴴ = 1 := V.prop.2
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, Matrix.mul_sub,
      Matrix.sub_mul, ← Matrix.mul_assoc V.val V.valᴴ, hv, Matrix.one_mul,
      Matrix.mul_assoc V.val, Matrix.mul_assoc Tᴴ, hu, Matrix.mul_one]
  rw [matrixRectAbs_unitary_left, rectHSNorm_sub_comm 1 (Tᴴ * U.val), ← ht,
    rectHSNorm_two_unitaries, rectHSNorm_conjTranspose] at h
  rwa [← rectHSNorm_unitary_mul 1 U, Matrix.mul_sub,
    ← matrixRectAbs_unitary_right_intertwine] at h

/-- The boundary cost for a single name. -/
noncomputable def boundary (u : Fin 27 → UnitaryMatrix d) (P : CMatrix d) (j : Fin 27) : ℝ :=
  rectHSNorm 1 (P * (u j).val - (u j).val * P)

/-- The multiplicities apply to generators. The factor two inside the norm
multiplies the squared cost of each residual by four. -/
noncomputable def budget (u : Fin 27 → UnitaryMatrix d) (Z : Fin 41 → CMatrix d)
    (P : CMatrix d) :=
  matrixCutError (fun j : Slot => u j.1) (fun i => (2 : ℂ) • Z i) P

theorem budget_row (u : Fin 27 → UnitaryMatrix d) (Z : Fin 41 → CMatrix d)
    (P : CMatrix d) (i : Fin 41) :
    (∑ j : Slot, boundary u P j.1 ^ 2) + 4 * rectHSNorm 1 (Z i * P) ^ 2 ≤
      budget u Z P := by
  unfold budget matrixCutError boundary
  refine add_le_add le_rfl ?_
  have t := single_le_sum
    (f := fun j : Fin 41 => rectHSNorm 1 ((2 : ℂ) • Z j * P) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  dsimp only at t
  rw [Matrix.smul_mul, rectHSNorm_smul, Complex.norm_two, mul_pow,
    show (2 : ℝ)^2 = 4 by norm_num] at t
  exact t

/-- The small-θ branch of weighted common threshold selection. -/
theorem weighted_cut (T : Matrix (Fin d) (Fin k) ℂ)
    (u : Fin 27 → UnitaryMatrix d) (v : Fin 27 → UnitaryMatrix k)
    (Z : Fin 41 → CMatrix d) {θ : ℝ} (hθ : 0 ≤ θ) (hle : θ ≤ 1/144)
    (hT : rectHSNorm 1 T = 1)
    (h : ∀ i, rectHSNorm 1 ((u i).val * T - T * (v i).val) ≤ θ)
    (hw : ∀ i, rectHSNorm 1 (Z i * T) ≤ θ) :
    ∃ P : CMatrix d, P ≠ 0 ∧ IsStarProjection P ∧
      budget u Z P ≤ (135*θ) * rectHSNorm 1 P ^ 2 := by
  let A := matrixRectAbs Tᴴ
  have ha : rectHSNorm 1 A = 1 := by
    dsimp only [A]
    rw [rectHSNorm_rectAbs, rectHSNorm_conjTranspose, hT]
  refine low_cut (matrixRectAbs_isHermitian Tᴴ) ha (fun j : Slot => u j.1)
    (fun i => (2 : ℂ) • Z i) ?_
  have hc : (∑ j : Slot, boundary u A j.1) ≤ ∑ _j : Slot, Real.sqrt 2 * θ :=
    sum_le_sum fun j _ => (weighted_comm T (u j.1) (v j.1)).trans
      (mul_le_mul_of_nonneg_left (h j.1) (Real.sqrt_nonneg _))
  have hr : (∑ i : Fin 41, rectHSNorm 1 ((2 : ℂ) • Z i * A) ^ 2) ≤
      ∑ _i : Fin 41, (2 * θ) ^ 2 := by
    refine sum_le_sum fun i _ => pow_le_pow_left₀ (rectHSNorm_nonneg _ _) ?_ 2
    dsimp only [A]
    rw [Matrix.smul_mul, rectHSNorm_smul, Complex.norm_two, weighted_norm]
    exact mul_le_mul_of_nonneg_left (hw i) (by norm_num)
  have ht := add_le_add (mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 2 by norm_num)) hr
  simp only [sum_const, card_univ, card_slot, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at ht
  refine ht.trans ?_
  have hs : Real.sqrt (2 : ℝ) ≤ 17/12 := by rw [Real.sqrt_le_iff]; norm_num
  linarith only [hθ, mul_le_mul_of_nonneg_right hle hθ, mul_le_mul_of_nonneg_right hs hθ]

#print axioms low_cut
#print axioms weighted_comm
#print axioms weighted_norm
#print axioms weighted_cut

end MIPStar.Connes.Cut
