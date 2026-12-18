module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# Clipping to an operator-norm ball

Right multiplication by a continuous function of the Gram operator truncates
its spectrum at the square of the requested norm. This works in arbitrary
unital C⋆-algebras and commutes with unital ⋆-homomorphisms.
-/

@[expose] public section

namespace MIPStar.Connes.MatrixKit
open scoped CStarAlgebra

/-- Multiply a singular value `s` by this factor at `t = s²`. -/
noncomputable def realRightNormFactor (K t : ℝ) : ℝ := K / Real.sqrt (max (K ^ 2) t)

theorem realRightNormFactor_continuous (K : ℝ) (hK : 0 < K) :
    Continuous (realRightNormFactor K) := by
  refine continuous_const.div (continuous_const.max continuous_id').sqrt fun t ↦ ?_
  exact (Real.sqrt_pos.mpr ((sq_pos_of_pos hK).trans_le (le_max_left _ t))).ne'

theorem realRightNormFactor_eq_one (K t : ℝ) (hK : 0 < K) (ht : t ≤ K ^ 2) :
    realRightNormFactor K t = 1 := by
  rw [realRightNormFactor, max_eq_left ht, Real.sqrt_sq hK.le, div_self hK.ne']

/-- On a Gram eigenvalue the effect of the two factors is exactly truncation. -/
theorem realRightNormFactor_gram (K t : ℝ) (hK : 0 < K) :
    realRightNormFactor K t * t * realRightNormFactor K t = min t (K ^ 2) := by
  rcases le_total t (K ^ 2) with ht | ht
  · rw [realRightNormFactor_eq_one K t hK ht, one_mul, mul_one, min_eq_left ht]
  · have ht' := (sq_pos_of_pos hK).trans_le ht
    rw [realRightNormFactor, max_eq_right ht, min_eq_right ht, mul_right_comm, ← sq,
      div_pow, Real.sq_sqrt ht'.le, div_mul_cancel₀ _ ht'.ne']

theorem realRightNormFactor_square_bound (K t : ℝ) (hK : 0 < K) (ht : 0 ≤ t) :
    ‖realRightNormFactor K t * t * realRightNormFactor K t‖ ≤ K ^ 2 := by
  rw [realRightNormFactor_gram K t hK, Real.norm_of_nonneg (le_min ht (sq_nonneg _))]
  exact min_le_right _ _

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Apply the truncating factor on the right, avoiding division by `|a|`. -/
noncomputable def cstarRightNormClamp (K : ℝ) (a : A) : A :=
  a * cfc (realRightNormFactor K) (star a * a)

theorem cstarRightNormClamp_gram (K : ℝ) (hK : 0 < K) (a : A) :
    star (cstarRightNormClamp K a) * cstarRightNormClamp K a =
      cfc (fun t => realRightNormFactor K t * t * realRightNormFactor K t) (star a * a) := by
  have hf := realRightNormFactor_continuous K hK
  have hs : IsSelfAdjoint (cfc (realRightNormFactor K) (star a * a)) := .cfc
  rw [cfc_mul (fun t ↦ realRightNormFactor K t * t) _ _ (hf.mul continuous_id').continuousOn
      hf.continuousOn, cfc_mul _ (fun t : ℝ ↦ t) _ hf.continuousOn, cfc_id' ℝ (star a * a),
    cstarRightNormClamp, star_mul, hs.star_eq]
  simp only [mul_assoc]

theorem cstarRightNormClamp_norm_le (K : ℝ) (hK : 0 < K) (a : A) :
    ‖cstarRightNormClamp K a‖ ≤ K := by
  apply (sq_le_sq₀ (norm_nonneg _) hK.le).mp
  rw [sq, ← CStarRing.norm_star_mul_self, cstarRightNormClamp_gram K hK]
  exact norm_cfc_le (sq_nonneg K) fun t ht ↦
    realRightNormFactor_square_bound K t hK (spectrum_star_mul_self_nonneg t ht)

theorem cstarRightNormClamp_eq_self (K : ℝ) (hK : 0 < K) (a : A) (ha : ‖a‖ ≤ K) :
    cstarRightNormClamp K a = a := by
  have h : (spectrum ℝ (star a * a)).EqOn (realRightNormFactor K) (fun _ ↦ 1) := by
    intro t ht
    refine realRightNormFactor_eq_one K t hK ((Real.le_norm_self _).trans ?_)
    refine (norm_apply_le_norm_cfc (fun x : ℝ ↦ x) _ ht).trans ?_
    rw [cfc_id' ℝ (star a * a), CStarRing.norm_star_mul_self, ← sq]
    exact (sq_le_sq₀ (norm_nonneg _) hK.le).mpr ha
  rw [cstarRightNormClamp, cfc_congr h, cfc_const_one ℝ (star a * a), mul_one]

theorem map_cstarRightNormClamp (φ : A →⋆ₐ[ℂ] B) (K : ℝ) (hK : 0 < K) (a : A) :
    φ (cstarRightNormClamp K a) = cstarRightNormClamp K (φ a) := by
  have hφ : IsSelfAdjoint (φ (star a * a)) := (IsSelfAdjoint.star_mul_self a).map φ
  rw [cstarRightNormClamp, map_mul,
    φ.map_cfc _ _ (realRightNormFactor_continuous K hK).continuousOn,
    map_mul, map_star, cstarRightNormClamp]

theorem exists_cstar_exact_norm_lift (φ : A →⋆ₐ[ℂ] B) (a : A) (K : ℝ) (hK : 0 ≤ K)
    (hbound : ‖φ a‖ ≤ K) : ∃ b : A, ‖b‖ ≤ K ∧ φ b = φ a := by
  rcases hK.eq_or_lt with rfl | hK
  · exact ⟨0, (norm_zero).le, (map_zero φ).trans (norm_le_zero_iff.mp hbound).symm⟩
  exact ⟨_, cstarRightNormClamp_norm_le K hK a,
    (map_cstarRightNormClamp φ K hK a).trans (cstarRightNormClamp_eq_self K hK _ hbound)⟩

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator in
theorem matrix_sqrt_mono {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : Matrix κ κ ℂ} (hA : 0 ≤ A) (hAB : A ≤ B) : CFC.sqrt A ≤ CFC.sqrt B := by
  letI : CStarAlgebra (Matrix κ κ ℂ) := {}
  have hs : MonotoneOn (CFC.sqrt : Matrix κ κ ℂ → _) (Set.Ici 0) := CFC.monotone_sqrt.monotoneOn _
  exact hs hA (hA.trans hAB) hAB

end MIPStar.Connes.MatrixKit
