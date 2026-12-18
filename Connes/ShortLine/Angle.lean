module

public import Connes.GyzInterface

@[expose] public section
/-!
# Distance of two complex lines

The sine of the angle bounds the operator distance between their
orthogonal projections. Split the difference into orthogonal parts
before estimating each part.
-/
namespace MIPStar.Connes.ShortLine
open ThomGame.Analysis
open scoped InnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev proj (x : H) := (ℂ ∙ x).starProjection

theorem split (x y : H) : ‖y‖^2 = ‖proj x y‖^2 + ‖y-proj x y‖^2 := by
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection y (ℂ ∙ x)
  rw [Submodule.starProjection_orthogonal_val] at h
  exact h

theorem unit {u : H} (hu : ‖u‖ = 1) (x : H) :
    proj u x = inner ℂ u x • u := by
  rw [proj,Submodule.starProjection_singleton,hu]
  norm_num

theorem reverse {u x : H} (hu : ‖u‖ = 1) (hx : x ≠ 0) :
    ‖u-proj x u‖^2 * ‖x‖^2 = ‖x-proj u x‖^2 := by
  have hn := norm_pos_iff.mpr hx
  have h : ‖proj x u‖^2*‖x‖^2 = ‖proj u x‖^2 := by
    rw [unit hu,proj,Submodule.starProjection_singleton,norm_smul,norm_smul,hu,mul_one,
      norm_div,RCLike.norm_ofReal,abs_of_nonneg (sq_nonneg _),
      norm_inner_symm u x]
    field_simp
  have hs := split x u
  rw [hu] at hs
  linarith only [split u x,congrArg (· * ‖x‖^2) hs,h]

theorem first {u x : H} (hu : ‖u‖ = 1) (y : H) :
    ‖proj u (y-proj x y)‖^2 ≤ ‖u-proj x u‖^2*‖y-proj x y‖^2 := by
  have hh : inner ℂ (proj x u) (y-proj x y) = 0 := by
    rw [← inner_conj_symm]
    rw [(ℂ ∙ x).starProjection_inner_eq_zero y _ ((ℂ ∙ x).starProjection_apply_mem u),map_zero]
  rw [unit hu,norm_smul,hu,mul_one,← mul_pow]
  have h := norm_inner_le_norm (𝕜 := ℂ) (u-proj x u) (y-proj x y)
  rw [inner_sub_left,hh,sub_zero] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem second {u x : H} {r : ℝ} (h : ‖x-proj u x‖^2 ≤ r*‖x‖^2) (y : H) :
    ‖proj x y-proj u (proj x y)‖^2 ≤ r*‖proj x y‖^2 := by
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ((ℂ ∙ x).starProjection_apply_mem y)
  change a • x = proj x y at ha
  rw [← ha,map_smul,← smul_sub,norm_smul,norm_smul,mul_pow,mul_pow,mul_left_comm r]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem angle {u x : H} {r : ℝ} (hu : ‖u‖ = 1) (hx : x ≠ 0)
    (h : ‖x-proj u x‖^2 ≤ r*‖x‖^2) : ‖proj u - proj x‖ ≤ Real.sqrt r := by
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans h)
    (pow_pos (norm_pos_iff.mpr hx) 2)
  have ha : ‖u-proj x u‖^2 ≤ r := by
    apply (mul_le_mul_iff_left₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mp
    rw [reverse hu hx]
    exact h
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro y
  have hp := (first (x:=x) hu y).trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  have hq := second h y
  have he := (ℂ ∙ u).starProjection_inner_eq_zero (proj x y) _
    ((ℂ ∙ u).starProjection_apply_mem (y-proj x y))
  have hh : (proj u-proj x) y = proj u (y-proj x y) - (proj x y-proj u (proj x y)) := by
    rw [_root_.sub_apply,map_sub]
    abel
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ Real.sqrt r*‖y‖)).mp
  rw [hh,norm_sub_rev,norm_sub_sq (𝕜 := ℂ),he,mul_pow,Real.sq_sqrt hr]
  simp only [map_zero,mul_zero,sub_zero]
  linarith only [hp,hq,congrArg (r * ·) (split x y)]

end
end MIPStar.Connes.ShortLine
