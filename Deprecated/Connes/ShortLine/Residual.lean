import Connes.ShortLine.Residual

/-! Declarations formerly in `Connes.ShortLine.Residual` that no main theorem uses. -/

/-! A nearly fixed vector selects the same line as the high eigenvector. -/
namespace MIPStar.Connes.ShortLine
open AltPort
open scoped InnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {T L : H →L[ℂ] H} {b r : ℝ} {u x : H}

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
