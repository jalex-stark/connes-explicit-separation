import Connes.PinBalance.Table
import Connes.PinBalance.Honest
import Connes.PinBalance.Finite
import Connes.PinBalance.Extend
import Connes.PinSide.Final

/-! Changing which side sees each row preserves the exact value and quantitative separation. -/
namespace MIPStar.Connes.PinBalance

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open PinScore
open PinSide

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)
variable (e : Fin l → Fin w)
variable (left : Fin l → Bool)

variable (hs : Ready s) (he : Free s e)
include hs he

theorem co (hm : SyncScore.Model (spec s).played (BinaryScore.bits rfl)) :
    (verifier s e left).coValue = base s := by
  obtain ⟨H,_,_,_,T,ht⟩ := attainable s e left hs he hm
  have h : (verifier s e left).total = 1 * (sizeWeight s : ℝ) := by rw [one_mul,total]
  have k := exact_score _ _ (2 * ((draws s).length : ℝ)) _ (denominator s hs) one_pos h
    T.corr T.corr_isProb (by rw [ht,one_mul])
  unfold base
  refine le_antisymm ((verifier s e left).coValue_le
    ((verifier s e left).winProb_nonneg T.corr_isProb |>.trans_eq k)
    fun _ _ _ _ S => ?_) (k.ge.trans ((verifier s e left).le_coValue T))
  exact ceiling _ _ _ _ (denominator s hs) one_pos h S.corr S.corr_isProb
    (by rw [one_mul]; exact co_bound S s e left hs he)

theorem finite (ha : Active s) {δ : ℝ} (hq : (game s).qValue ≤ 1-δ) :
    (verifier s e left).qValue ≤ base s - gap s δ := by
  have ht : (verifier s e left).total = 1 * (sizeWeight s : ℝ) := by rw [one_mul,total]
  have h := cap (verifier s e left) _ (9/25 * (((spec s).pairs.length : ℝ)*δ) +
    2 * (draws s).length) _ (denominator s hs) one_pos ht
    (fun _ _ _ _ _ _ S => by rw [one_mul]; exact finite_bound s e left hs ha he hq S)
  exact h.trans_eq (by unfold base gap; ring)

variable {k m : ℕ} (σ : (Fin k ⊕ Fin m) ≃ Fin l)

theorem values [NeZero w] (ha : Active s)
    (hm : SyncScore.Model (spec s).played (BinaryScore.bits rfl))
    {δ : ℝ} (hq : (game s).qValue ≤ 1-δ) :
    (compile s e σ).coValue = base s ∧ (compile s e σ).qValue ≤ base s - gap s δ := by
  rw [CGame.coValue,CGame.qValue,← (transport s e σ).co_eq,← (transport s e σ).q_eq]
  have hr := supported s e σ
  exact ⟨(Support.co_eq _ _ _ hr).trans (co s e (side σ) hs he hm),
    (Support.q_le _ _ _ hr).trans (finite s e (side σ) hs he ha hq)⟩


#print axioms co
#print axioms finite
#print axioms values
end MIPStar.Connes.PinBalance
