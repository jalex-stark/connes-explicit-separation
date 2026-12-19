import Connes.PinScore.Orthogonal
import Connes.PinScore.Weighted

/-! A weighted Cauchy bound for effects and a contraction defect estimate. -/
namespace MIPStar.Connes.PinSide

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open PinScore
open BinaryScore
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {A B C T R : H →L[ℂ] H}

theorem upper (ha : Effect A) (x : H) : dprod x (A x) ≤ ‖x‖^2 := by
  have h : 0 ≤ dprod x ((1-A) x) := ha.2.re_inner_nonneg_right x
  rwa [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,dot_sub,
    dprod_self,sub_nonneg] at h

theorem plus (x y : H) : 2 * dprod x y ≤ ‖x‖^2 + ‖y‖^2 := by
  have h := sq_nonneg ‖x-y‖
  rw [norm_diff] at h
  linarith only [h]

theorem cauchy (ha : Effect A) (x y : H) :
    2 * dprod x (A y) ≤ dprod x (A x) + dprod y (A y) := by
  have h : 0 ≤ dprod (x-y) (A (x-y)) := ha.1.re_inner_nonneg_right _
  rw [map_sub,dot_sub',dot_sub,dot_sub,← ha.flip y x,dprod_swap (A y)] at h
  linarith only [h]

theorem five (ha : Effect A) (x y : H) :
    2 * dprod x (A y) ≤ ‖x‖^2/5 + 5 * dprod y (A y) := by
  have h := cauchy ha x (y+y+y+y+y)
  simp only [map_add,dot_add,dot_add'] at h
  linarith only [h,upper ha x]

theorem reserve (ha : Effect A) (ψ : H) :
    dprod (A ψ) ((1-A) (A ψ)) ≤ dprod ψ (A ψ) - ‖A ψ‖^2 := by
  have h : 0 ≤ dprod (ψ-A ψ) (A (ψ-A ψ)) := ha.1.re_inner_nonneg_right _
  rw [map_sub,dot_sub',dot_sub,dot_sub,← ha.flip ψ (A ψ),dprod_self] at h
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,dot_sub,dprod_self]
  linarith only [h]

#print axioms cauchy
#print axioms five
#print axioms reserve
end MIPStar.Connes.PinSide
