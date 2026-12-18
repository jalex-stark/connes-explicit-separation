module

public import Connes.ShortLine.Angle

@[expose] public section
/-! A nearly fixed vector selects the same line as the high eigenvector. -/
namespace MIPStar.Connes.ShortLine
open ThomGame.Analysis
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
    rw [_root_.sub_apply,hz,sub_zero] at h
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

theorem transport (ht : T.toLinearMap.IsSymmetric) (hu : ‖u‖ = 1) (he : T u = (b:ℂ) • u)
    (hb : b ≤ 1) (hn : ‖T-proj u‖ ≤ 1/2) (hl : ‖L-proj u‖ ≤ Real.sqrt (58*r))
    (hx : x ≠ 0) (hs : dirichlet T x ≤ 15/2*r*‖x‖^2) :
    ‖L-proj x‖ ≤ Real.sqrt (132*r) := by
  have h := angle hu hx (r:=15*r) (by linarith only [hs,residual ht he hb hn x])
  have hd := norm_add_le (L-proj u) (proj u-proj x)
  rw [sub_add_sub_cancel] at hd
  refine (hd.trans (add_le_add hl h)).trans ?_
  have hr : 0 ≤ r := by
    have ht' : 0 ≤ 15*r*‖x‖^2 := by
      linarith only [hs,residual ht he hb hn x,sq_nonneg ‖x-proj u x‖]
    have ha := nonneg_of_mul_nonneg_left ht' (pow_pos (norm_pos_iff.mpr hx) 2)
    linarith only [ha]
  apply Real.le_sqrt_of_sq_le
  nlinarith only [Real.sq_sqrt (by positivity : 0 ≤ 58*r),Real.sq_sqrt (by positivity : 0 ≤ 15*r),
    sq_nonneg (Real.sqrt (58*r)-2*Real.sqrt (15*r)),hr]

end
end MIPStar.Connes.ShortLine
