import Connes.PinSide.Local
import Connes.PinSide.Ledger
import Connes.PinScore.Operators

/-! Both directional estimates apply pointwise to every allowed strategy. -/
namespace MIPStar.Connes.PinSide

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open PinScore
open BinaryScore
open scoped ComplexOrder

variable {l w : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (S : CoStrategy (Slot l w) (Slot l w) Bit Bit H)
variable [NeZero l] (s : Scheme l w) (e : Fin l → Fin w)

theorem no_right (x y : Slot l w) :
    S.corr x y 0 1 + S.corr x y 1 1 = 1-dprod (S.bob y 0 S.ψ) S.ψ := by
  have h := EventScore.corr_r S x y (opp 0)
  rw [right_opp,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    dot_sub,dprod_self,S.norm_ψ,one_pow, dprod_swap] at h
  rw [Fin.sum_univ_two] at h
  exact h

theorem item_eq (d : Draw l w) :
    item s e S.corr d =
      tariff (S.alice (yes (s d.1).key) (s d.1).key.2) (S.alice (yes d.2) d.2.2)
        (S.bob (yes (s d.1).key) (s d.1).key.2) (S.bob (yes d.2) d.2.2)
        (S.bob (row d.1) 0) S.ψ := by
  simp only [item,hit,PinScore.label,detail,no_right,PinScore.penalty]
  simp only [reverse,observation,left_opp,tariff]
  ring

theorem minimum (d : Draw l w) : 2 ≤ item s e S.corr d := by
  rw [item_eq]
  exact floor (left_fx S _ _) (left_fx S _ _) (right_fx S _ _) (right_fx S _ _)
    (right_fx S _ _) (S.comm _ _ _ _) (S.comm _ _ _ _) (S.comm _ _ _ _)
    (S.comm _ _ _ _) (S.comm _ _ _ _) (S.comm _ _ _ _) _

theorem co_bound (hs : Ready s) (he : Free s e) :
    2 * ((draws s).length : ℝ) ≤ cost (board s e) S.corr := by
  rw [book _ _ _ hs he]
  induction draws s with
  | nil => simp
  | cons d L ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
    linarith only [ih,minimum S s e d]

#print axioms item_eq
#print axioms minimum
#print axioms co_bound
end MIPStar.Connes.PinSide
