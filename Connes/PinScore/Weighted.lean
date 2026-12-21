import Connes.PinScore.Effects

/-! The weighted Cauchy inequality controls the failure of one implication. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open BinaryScore
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {U V P Q R : H →L[ℂ] H}

theorem sand (hu : Effect U) (hv : Effect V) (uv : Commute U V) (ψ : H) :
    dprod (U ψ) (V (U ψ)) ≤ pair U V ψ := by
  have h := hu.mul (hu.neg.mul hv (compatible' uv))
    (((Commute.one_right U).sub_right (Commute.refl U)).mul_right uv)
  have k : 0 ≤ dprod ψ (U ((1-U) (V ψ))) := h.1.re_inner_nonneg_right ψ
  rw [← hu.flip, ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    switch uv] at k
  simpa [dprod,pair,sub_nonneg] using k

theorem weighted (hv : Effect V) (x y : H) : -2 * dprod x (V y) ≤
    dprod x (V x) + dprod y (V y) := by
  have h : 0 ≤ dprod (x+y) (V (x+y)) := hv.1.re_inner_nonneg_right _
  have h' : dprod (x+y) (V (x+y)) = dprod x (V x) + dprod y (V x) +
      (dprod x (V y)+dprod y (V y)) := by
    simp only [map_add,dprod,inner_add_left,inner_add_right,Complex.add_re]
  rw [h',← hv.flip y x,dprod_swap (V y)] at h
  linarith only [h]

#print axioms sand
#print axioms weighted
end MIPStar.Connes.PinScore
