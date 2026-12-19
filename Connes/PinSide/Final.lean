import Connes.PinSide.Table
import Connes.PinSide.Honest
import Connes.PinSide.Finite
import Connes.PinScore.RowsValue
import Connes.PinScore.Bounds

/-! The 61-sign compiler in general dimension. -/
namespace MIPStar.Connes.PinSide

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open PinScore

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)
variable (e : Fin l → Fin w)

noncomputable def base := 1 - 2 * ((draws s).length : ℝ) / (sizeWeight s : ℝ)
noncomputable def gap (δ : ℝ) :=
  9/25 * (((spec s).pairs.length : ℝ) * δ) / (sizeWeight s : ℝ)

variable (hs : Ready s) (he : Free s e)
include hs

theorem denominator : 0 < (sizeWeight s : ℝ) := by
  have ht : (s 0).tests ≠ [] := hs.present 0
  obtain ⟨t,h⟩ := List.exists_mem_of_ne_nil _ ht
  have hd := List.length_pos_of_mem ((mem_draws s (0,t)).mpr h)
  exact_mod_cast show 0 < sizeWeight s by rw [sizeWeight]; omega

include he

theorem co (hm : SyncScore.Model (spec s).played (BinaryScore.bits rfl)) :
    (board s e).coValue = base s := by
  obtain ⟨H,_,_,_,T,ht⟩ := attainable s e hs he hm
  have h : (board s e).total = 1 * (sizeWeight s : ℝ) := by rw [one_mul,total_board]
  have k := exact_score _ _ (2 * ((draws s).length : ℝ)) _ (denominator s hs) one_pos h
    T.corr T.corr_isProb (by rw [ht,one_mul])
  unfold base
  refine le_antisymm ((board s e).coValue_le
    ((board s e).winProb_nonneg T.corr_isProb |>.trans_eq k)
    fun _ _ _ _ S => ?_) (k.ge.trans ((board s e).le_coValue T))
  exact ceiling _ _ _ _ (denominator s hs) one_pos h S.corr S.corr_isProb
    (by rw [one_mul]; exact co_bound S s e hs he)

theorem finite (ha : Active s) {δ : ℝ} (hq : (game s).qValue ≤ 1-δ) :
    (board s e).qValue ≤ base s - gap s δ := by
  have ht : (board s e).total = 1 * (sizeWeight s : ℝ) := by rw [one_mul,total_board]
  have h := cap (board s e) _ (9/25 * (((spec s).pairs.length : ℝ)*δ) +
    2 * (draws s).length) _ (denominator s hs) one_pos ht
    (fun _ _ _ _ _ _ S => by rw [one_mul]; exact finite_bound s e hs ha he hq S)
  exact h.trans_eq (by unfold base gap; ring)

theorem values [NeZero w] (ha : Active s)
    (hm : SyncScore.Model (spec s).played (BinaryScore.bits rfl))
    {δ : ℝ} (hq : (game s).qValue ≤ 1-δ) :
    (compile s e).coValue = base s ∧ (compile s e).qValue ≤ base s - gap s δ := by
  rw [CGame.coValue,CGame.qValue,← (transport s e).co_eq,← (transport s e).q_eq]
  have hr := signs_only s e
  exact ⟨(RowsOnly.co_eq _ _ hr).trans (co s e hs he hm),
    (RowsOnly.q_le _ _ hr).trans (finite s e hs he ha hq)⟩

#print axioms denominator
#print axioms co
#print axioms finite
#print axioms values
end MIPStar.Connes.PinSide
