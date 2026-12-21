import Deprecated.Connes.PinScore.Reverse
import Deprecated.Connes.PinScore.Finite

/-! The lower bounds on total losses hold in both orientations. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open BinaryScore (reject cost)

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)
variable (p : Sheet l w)

theorem twin_cost : cost (twin s) p = cost (one s) p + cost (one s) (reverse p) := by
  simp only [cost,twin,one,add_mul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun y _ => congrArg (_ * ·) ?_
  unfold reject
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [test_swap]; rfl

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem co_bound (hs : Ready s) (S : CoStrategy (Slot l w) (Slot l w) Bit Bit H) :
    ((draws s).length : ℝ) ≤ cost (one s) S.corr := by
  rw [cost_one _ _ hs]
  induction draws s with
  | nil => simp
  | cons d L ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
    linarith only [ih,floor S s d]

theorem twin_co (hs : Ready s) (S : CoStrategy (Slot l w) (Slot l w) Bit Bit H) :
    2 * ((draws s).length : ℝ) ≤ cost (twin s) S.corr := by
  rw [twin_cost,← swapCo_corr,two_mul]
  exact add_le_add (co_bound s hs S) (co_bound s hs _)

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem twin_finite (hs : Ready s) (ha : Active s) {δ : ℝ}
    (hq : (game s).qValue ≤ 1-δ) (S : QStrategy (Slot l w) (Slot l w) Bit Bit ι κ) :
    2 * (((spec s).pairs.length : ℝ) * δ + ((draws s).length : ℝ)) ≤ cost (twin s) S.corr := by
  rw [twin_cost,← swapQ_corr,two_mul]
  exact add_le_add (finite_bound S s hs ha hq) (finite_bound _ s hs ha hq)

#print axioms twin_cost
#print axioms co_bound
#print axioms twin_co
#print axioms twin_finite
end MIPStar.Connes.PinScore
