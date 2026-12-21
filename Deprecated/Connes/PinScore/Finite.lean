import Connes.PinScore.OldTest
import Deprecated.Connes.PinScore.Accumulate
import Deprecated.Connes.PinScore.Link
import LeanMipstar.Game.Projective

/-! Calibration of arbitrary finite strategies by projective dilation and decoding. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open BinaryScore (reject cost)

variable {l w : ℕ}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (S : QStrategy (Slot l w) (Slot l w) Bit Bit ι κ) (hS : S.IsProjective)
variable (s : Scheme l w)

variable [NeZero l]

theorem charge_finite (i : Fin l) (t : Pin w) :
    primaryLoss s (decode S hS s).corr i + secondaryLoss (decode S hS s).corr i t + 1 ≤
      charge s S.corr (i,t) := by
  rw [primary_loss,secondary_loss,← S.corr_toCo,charge_eq]
  exact recovery (left_fx S.toCo _ _) (right_fx S.toCo _ _) (left_fx S.toCo _ _)
    (right_fx S.toCo _ _) (right_fx S.toCo _ _) (S.toCo.comm _ _ _ _) (S.toCo.comm _ _ _ _)
    (S.toCo.comm _ _ _ _) (S.toCo.comm _ _ _ _) (S.toCo.comm _ _ _ _)
    (left_id S hS _ _) (right_id S hS _ _) _

theorem finite_bound (hs : Ready s) (ha : Active s) {δ : ℝ}
    (hq : (game s).qValue ≤ 1-δ) :
    ((spec s).pairs.length : ℝ) * δ + ((draws s).length : ℝ) ≤ cost (one s) S.corr := by
  obtain ⟨I,J',_,_,_,_,T,hT,h⟩ := S.exists_projective
  rw [← h]
  apply le_trans _ (accumulate s hs ha _ (decode T hT s).corr_isProb _ (charge_finite T hT s))
  have hp : (0:ℝ) < (spec s).played.total := by
    rw [FiniteSpec.total]
    exact_mod_cast Clip.positive s
  rw [BinaryScore.cost_eq _ _ (decode T hT s).corr_isProb hp.ne',FiniteSpec.total]
  have hq' : (spec s).played.winProb (decode T hT s).corr ≤ 1-δ :=
    ((spec s).played.le_qValue _).trans hq
  exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith only [hq']) (by positivity)) _

#print axioms charge_finite
#print axioms finite_bound
end MIPStar.Connes.PinScore
