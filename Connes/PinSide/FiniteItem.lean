import Connes.PinSide.Choose
import Connes.PinSide.Calibration

/-! Every active sign comparison is dominated by its excess calibrated cost. -/
namespace MIPStar.Connes.PinSide

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open PinScore

variable {l w : ℕ}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (S : QStrategy (Slot l w) (Slot l w) Bit Bit ι κ) (hS : S.IsProjective)
variable (s : Scheme l w)

variable [NeZero l] (e : Fin l → Fin w) (g : Fin l → Pin w)

noncomputable def restore := PinScore.decode (delegate S g) (delegated S hS g) s

theorem comparison (i : Fin l) (t : Pin w)
    (h : marker S s i (g i) ≤ marker S s i t) :
    primaryLoss s (restore S hS s g).corr i + secondaryLoss (restore S hS s g).corr i t ≤
      25 / 9 * (item s e S.corr (i,t) - 2) := by
  rw [restore,primary_loss,secondary_loss,← S.corr_toCo,item_eq,use_tag]
  exact recover (left_fx S.toCo _ _) (left_fx S.toCo _ _) (right_fx S.toCo _ _)
    (right_fx S.toCo _ _) (right_fx S.toCo _ _) (left_fx S.toCo (yes (g i)) (g i).2)
    (S.toCo.comm _ _ _ _) (S.toCo.comm _ _ _ _) (S.toCo.comm _ _ _ _)
    (S.toCo.comm _ _ _ _) (S.toCo.comm _ _ _ _) (S.toCo.comm _ _ _ _) (S.toCo.comm _ _ _ _)
    (left_id S hS _ _) (right_id S hS _ _) _ h

#print axioms restore
#print axioms comparison
end MIPStar.Connes.PinSide
