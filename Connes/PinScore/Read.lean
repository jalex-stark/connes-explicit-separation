import Connes.PinScore.Match
import Connes.PinScore.Operators

/-! A positive row answer has the correct marginal and forces the selected sign. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open EventScore (Right corr_dot corr_l corr_r)
open BinaryScore (bits dprod dprod_swap)
open SyncScore (event Model agree symmetry)

variable {l w : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (S : CoStrategy (Right (Fin l) (Fin w) J) (Right (Fin l) (Fin w) J) Bool Bool H)
    (hs : ∀ z a b, a ≠ b → S.corr z z a b = 0)

include hs

theorem diagonal (x : Slot l w) (a : Bit) : disagrees (reduce S).corr x a = 0 := by
  have h : a ≠ opp a := by fin_cases a <;> decide
  rw [disagrees,synchronized S hs _ _ _ h, synchronized S hs _ _ _ h.symm,add_zero]

theorem unmarked (i : Fin l) (z : Slot l w) :
    (reduce S).corr (row i) z 1 0 + (reduce S).corr (row i) z 1 1 = 1-prob S i 0 := by
  rw [no,← sum_prob S hs]
  rfl

theorem conditioned (i : Fin l) (k : Pin w)
    (h : dprod (branch S i 0) (pin S k) = prob S i 0) :
    (reduce S).corr (row i) (yes k) 0 (opp k.2) = 0 := by
  rw [corr_dot,right_opp,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    dot_sub]
  exact sub_eq_zero.mpr ((sum_prob S hs i 0).trans h.symm)

theorem pair_pin (k t : Pin w) :
    (reduce S).corr (yes k) (yes t) k.2 t.2 = dprod (pin S k) (pin S t) := by
  rw [corr_dot,agree (reduce S) (synchronized S hs)]
  rfl

#print axioms diagonal
#print axioms unmarked
#print axioms conditioned
#print axioms pair_pin
end MIPStar.Connes.PinScore
