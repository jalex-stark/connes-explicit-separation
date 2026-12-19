import Connes.PinBalance.Ledger
import Connes.PinSide.Honest

/-! The honest synchronous strategy is indifferent to the choice of orientation. -/
namespace MIPStar.Connes.PinBalance

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open BinaryScore (reject cost)
open PinScore
open PinSide

variable {l w : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (S : CoStrategy (Slot l w) (Slot l w) Bit Bit H)
variable [NeZero l] (s : Scheme l w) (e : Fin l → Fin w)
variable (left : Fin l → Bool)

theorem co_bound (hs : Ready s) (he : Free s e) :
    2 * ((draws s).length : ℝ) ≤ cost (verifier s e left) S.corr := by
  have h (d : Draw l w) : 2 ≤ bill s e left S.corr d := by
    unfold bill chargeAt
    split
    · rw [← swapCo_corr]; exact minimum _ _ _ _
    · exact minimum _ _ _ _
  rw [ledger _ _ _ _ hs he]
  induction draws s with
  | nil => simp
  | cons d L ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
    linarith only [ih,h d]

theorem attainable (hr : Ready s) (he : Free s e)
    (hm : SyncScore.Model (spec s).played (BinaryScore.bits rfl)) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (T : CoStrategy (Slot l w) (Slot l w) Bit Bit H),
      cost (verifier s e left) T.corr = 2 * ((draws s).length : ℝ) := by
  obtain ⟨H',_,_,_,T,ht,he',hc',hz'⟩ := hm
  refine ⟨H',inferInstance,inferInstance,inferInstance,reduce T,?_⟩
  rw [ledger s e left _ hr he]
  have k : (draws s).map (bill s e left (reduce T).corr) =
      (draws s).map (fun _ => (2 : ℝ)) := by
    apply List.map_congr_left
    intro d hd
    simpa only [bill,chargeAt,reversed T ht,ite_self] using
      exact_item T ht hc' hz' s he' e d hd
  rw [k]
  simp [List.map_const',mul_comm]

#print axioms co_bound
#print axioms attainable
end MIPStar.Connes.PinBalance
