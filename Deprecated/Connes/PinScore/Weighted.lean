import Deprecated.Connes.PinScore.WeightedBase
import Deprecated.Connes.BinaryScore.Penalty
import Deprecated.Connes.EventScore.Setup

/-! Declarations formerly in `Connes.PinScore.Weighted` that no main theorem uses. -/

/-! The weighted Cauchy inequality controls the failure of one implication. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open BinaryScore
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {U V P Q R : H →L[ℂ] H}

theorem one_side (hu : Effect U) (hv : Effect V) (hp : Effect P)
    (uv : Commute U V) (pv : Commute P V) (ψ : H) :
    2 * dprod (U (V ψ)) (P ψ) ≤ 3 * pair P V ψ + pair (1-U) V ψ := by
  have h := weighted hv (P ψ) ((1-U) ψ)
  have l := sand hu.neg hv (compatible' uv) ψ
  have r := sand hp hv pv ψ
  have eq : dprod (P ψ) (V ((1-U) ψ)) = pair P V ψ - dprod (U (V ψ)) (P ψ) := by
    rw [← switch (compatible' uv), dprod_swap (U (V ψ))]
    simp [pair,dprod]
  rw [eq] at h
  linarith only [l,r,h]

end MIPStar.Connes.PinScore
