import Connes.HalfGap.Base
import Connes.HalfGap.Game.Align
import Connes.HalfGap.Game.Dense

/-! Two- and four-slot requirements for the construction. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

def tests := powersetCard 2 (univ : Family) ∪ powersetCard 4 univ

lemma test_eq {r : Family} : r ∈ tests ↔ r.card = 2 ∨ r.card = 4 := by simp [tests]

def cap (r : Family) : ℕ := if r.card = 2 then 8 else 1

lemma total_hits {S : Finset Family} (hs : S ⊆ pool) (r : Family) :
    (∑ s ∈ S, hits r s) ≤ 64 * (64-r.card).choose (20-r.card) := by
  have e (s : Family) : hits r s = ∑ a : Slot, if r ⊆ shift a s then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,hits]
  simp_rw [e]
  rw [sum_comm]
  refine le_trans (b:=∑ _a : Slot, (64-r.card).choose (20-r.card)) (sum_le_sum ?_) ?_
  · intro a _
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    have h : (S.filter fun t => r ⊆ shift a t) ⊆ includeAll (shift a r) := by
      intro t ht
      rw [mem_filter,subset_shift] at ht
      rw [includeAll,mem_filter]
      exact ⟨hs ht.1,ht.2⟩
    exact (card_le_card h).trans ((contains _).trans_eq (by rw [shifted]))
  · rw [sum_const,card_univ,card_slot,smul_eq_mul]

lemma limit {S : Finset Family} (hs : S ⊆ pool) (hd : 85*pool.card ≤ 100*S.card)
    {r : Family} (hr : r ∈ tests) :
    10 * (∑ s ∈ S, hits r s) ≤ (if r.card = 2 then 71 else 6)*S.card := by
  have z := total_hits hs r
  rw [count,show Nat.choose 64 20 = 19619725782651120 by decide +kernel] at hd
  rcases test_eq.mp hr with h|h <;> rw [h] at z ⊢
  · rw [show (64-2:ℕ).choose (20-2) = 1849081298960175 by decide +kernel] at z
    simp only [if_true]
    omega
  · rw [show (64-4:ℕ).choose (20-4) = 149608375854525 by decide +kernel] at z
    rw [if_neg (by decide)]
    omega

end MIPStar.GapFormal.HalfGap.Incidence
end
