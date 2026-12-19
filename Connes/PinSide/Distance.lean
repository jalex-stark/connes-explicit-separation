import Connes.PinSide.Residual
import Connes.PinSide.Impulse

/-! One-sided calibration with coefficient four fifths, valid for all commuting effects. -/
namespace MIPStar.Connes.PinSide

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open PinScore
open BinaryScore
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {A B C T R : H →L[ℂ] H}

theorem expansion (ha : Effect A) (B C T : H →L[ℂ] H) (ψ : H) :
    dprod (T ψ) ψ - dprod (T ψ) (A (C ψ)) =
      pair (1-A) T ψ - dprod ((1-A) (T ψ)) ((1-C) ψ) +
      dprod ((1-B) (T ψ)) ((1-C) ψ) + dprod (B (T ψ)) ((1-C) ψ) := by
  rw [pair,dprod_swap ((1-A) ψ)]
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,dot_sub,
    dot_sub',ha.flip]
  ring

theorem calibration (ha : Effect A) (hb : Effect B) (hc : Effect C) (ht : Effect T)
    (ac : Commute A C) (bc : Commute B C) (at' : Commute A T)
    (bt : Commute B T) (ψ : H) :
    4/5 * ‖T ψ - A (C ψ)‖^2 ≤ pair A C ψ - dprod (T ψ) ψ +
      4 * pair (1-A) T ψ + 4 * pair (1-B) T ψ + 8 * mismatch B C ψ := by
  have h := ht.bound ψ
  rw [dprod_swap] at h
  have hm : pair B (1-C) ψ ≤ mismatch B C ψ := by
    exact le_add_of_nonneg_right ((sq_nonneg _).trans (joint hb.neg hc (compatible' bc) ψ))
  linarith only [h,hm,norm_diff (T ψ) (A (C ψ)),expansion ha B C T ψ,
    negative ha hb hc ht at' bt ψ,positive hb hc ht bt ψ, auxiliary ha hb hc ac bc (T ψ) ψ]

#print axioms calibration
end MIPStar.Connes.PinSide
