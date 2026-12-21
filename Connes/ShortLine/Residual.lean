import Connes.ShortLine.Angle

/-! A nearly fixed vector selects the same line as the high eigenvector. -/
namespace MIPStar.Connes.ShortLine
open AltPort
open scoped InnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {T L : H →L[ℂ] H} {b r : ℝ} {u x : H}

abbrev dirichlet (T : H →L[ℂ] H) (x : H) := ‖x‖^2 - (inner ℂ x (T x)).re

theorem residual (ht : T.toLinearMap.IsSymmetric) (he : T u = (b:ℂ) • u)
    (hb : b ≤ 1) (hn : ‖T-proj u‖ ≤ 1/2) (x : H) :
    ‖x-proj u x‖^2 ≤ 2 * dirichlet T x := by
  let p := proj u x
  let z := x-p
  have hm := (ℂ ∙ u).starProjection_apply_mem x
  have hp : T p = (b:ℂ) • p := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
    change c • u = p at hc
    rw [← hc,map_smul,he,smul_comm]
  have hz : proj u z = 0 := by
    have h : proj u p = p := (ℂ ∙ u).starProjection_eq_self_iff.mpr hm
    rw [show z = x-p from rfl,map_sub,h]
    exact sub_self p
  have hl : inner ℂ z p = 0 := (ℂ ∙ u).starProjection_inner_eq_zero x p hm
  have h₁ : inner ℂ z (T p) = 0 := by rw [hp,inner_smul_right,hl,mul_zero]
  have h₂ : inner ℂ p (T z) = 0 := by
    rw [← inner_conj_symm]
    have hh : inner ℂ (T z) p = inner ℂ z (T p) := ht z p
    rw [hh,h₁,map_zero]
  have h₃ : (inner ℂ p (T p)).re ≤ ‖p‖^2 := by
    rw [hp,inner_smul_right,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow]
    change ((b:ℂ) * ((‖p‖^2:ℝ):ℂ)).re ≤ _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_le_of_le_one_left (sq_nonneg _) hb
  have h₄ : (inner ℂ z (T z)).re ≤ 1/2*‖z‖^2 := by
    have h := ((T-proj u).le_opNorm z).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    rw [ContinuousLinearMap.sub_apply,hz,sub_zero] at h
    have hi : (inner ℂ z (T z)).re ≤ ‖z‖ * ‖T z‖ := re_inner_le_norm (𝕜:=ℂ) z (T z)
    linarith only [hi,mul_le_mul_of_nonneg_left h (norm_nonneg z)]
  have hx : inner ℂ x (T x) = inner ℂ z (T z) + inner ℂ p (T p) := by
    conv_lhs => rw [show x = z+p from (sub_add_cancel x p).symm]
    rw [map_add,inner_add_left,inner_add_right,inner_add_right,h₁,h₂,add_zero,zero_add]
  unfold dirichlet
  rw [hx,Complex.add_re]
  change ‖z‖^2 ≤ _
  have hv : ‖x‖^2 = ‖p‖^2 + ‖z‖^2 := split u x
  linarith only [h₃,h₄,hv]

end
end MIPStar.Connes.ShortLine
