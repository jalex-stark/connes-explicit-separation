import Connes.PinScore.Effects

/-! Consistency of two effects controls their distance on the state. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open BinaryScore
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {U V P Q R : H →L[ℂ] H}

theorem dot_sub (x y z : H) : dprod x (y-z) = dprod x y - dprod x z :=
  by simp [dprod]

theorem dot_sub' (x y z : H) : dprod (x-y) z = dprod x z - dprod y z :=
  by simp [dprod]

theorem norm_diff (x y : H) : ‖x-y‖^2 = ‖x‖^2+‖y‖^2-2*dprod x y := by
  rw [← dprod_self, dot_sub',dot_sub,dot_sub,dprod_self,dprod_self,dprod_swap y x]
  ring

theorem dot_le (x y : H) : -2 * dprod x y ≤ ‖x‖^2 + ‖y‖^2 := by
  have h : 0 ≤ dprod (x+y) (x+y) := by rw [dprod_self]; positivity
  have h' : dprod (x+y) (x+y) = dprod x x + dprod y x + (dprod x y+dprod y y) := by
    simp only [dprod,inner_add_left,inner_add_right,Complex.add_re]
  rw [h',dprod_swap y x,dprod_self,dprod_self] at h
  linarith

theorem diff_bound (x y : H) : ‖x-y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
  rw [norm_diff]
  linarith only [dot_le x y]

theorem consistency (hu : Effect U) (hv : Effect V) (ψ : H) :
    ‖U ψ - V ψ‖^2 ≤ mismatch U V ψ := by
  rw [norm_diff]
  unfold mismatch
  have hl := total U V ψ
  rw [dprod_swap] at hl
  have hr := total V U ψ
  rw [dprod_swap,pair_swap V,pair_swap V] at hr
  change ‖U ψ‖^2 + ‖V ψ‖^2 - 2 * pair U V ψ ≤ _
  linarith only [hl,hr,hu.bound ψ,hv.bound ψ]

#print axioms consistency
end MIPStar.Connes.PinScore
