import Connes.PinSide.Secondary

/-! Bound the decoded secondary error using the closest available tag vector. -/
namespace MIPStar.Connes.PinSide

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open PinScore
open BinaryScore
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {A B C T R : H →L[ℂ] H}

theorem split10 (x y z : H) :
    ‖x-z‖^2 ≤ 10 * ‖x-y‖^2 + 10/9 * ‖y-z‖^2 := by
  have h := norm_add_le (x-y) (y-z)
  rw [sub_add_sub_cancel] at h
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  linarith only [sq_nonneg (9*‖x-y‖ - ‖y-z‖)]

theorem triangle (x y z v : H) :
    ‖x-v‖^2 ≤ 10 * ‖x-y‖^2 + 20/9 * (‖z-y‖^2 + ‖z-v‖^2) := by
  have h := diff_bound (z-v) (z-y)
  rw [sub_sub_sub_cancel_left] at h
  linarith only [h,split10 x y v]

theorem by_tag (ha : Effect A) (hb : Effect B) (hr : Effect R) (C T : H →L[ℂ] H) (ψ : H) :
    ‖B (A ψ) - A (C ψ)‖^2 ≤ 10 * mismatch A R ψ +
      20/9 * (‖T ψ - B (R ψ)‖^2 + ‖T ψ - A (C ψ)‖^2) := by
  have h := triangle (B (A ψ)) (B (R ψ)) (T ψ) (A (C ψ))
  rw [← map_sub] at h
  linarith only [h,hb.shrink (A ψ - R ψ),consistency ha hr ψ]

#print axioms triangle
#print axioms by_tag
end MIPStar.Connes.PinSide
