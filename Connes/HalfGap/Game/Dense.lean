import Connes.HalfGap.Base
import Connes.HalfGap.Game.Align

/-! Counting translations in a dense subpool. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

lemma large {n : ℕ} {I : Fin n → Family} (hn : n ≤ 826376) (h : ∀ j, I j ∈ pool) :
    85 * pool.card ≤ 100 * (usable I).card := by
  have r : 100*(avoidSelf ∪ avoidOld I).card ≤ 15*pool.card := by
    refine (Nat.mul_le_mul_left _ ((card_union_le _ _).trans
      (Nat.add_le_add self_le (old_le hn h)))).trans ?_
    rw [count]
    decide +kernel
  have k := card_sdiff_add_card_inter pool (avoidSelf ∪ avoidOld I)
  have l := card_le_card (inter_subset_right (s₁:=pool) (s₂:=avoidSelf ∪ avoidOld I))
  unfold usable
  omega

lemma nonempty_dense {S : Finset Family} (h : 85*pool.card ≤ 100*S.card) :
    S.Nonempty := by
  have g : 0 < pool.card := by rw [count]; decide +kernel
  exact card_pos.mp (by omega)

def hits (r t : Family) := (univ.filter fun a => r ⊆ shift a t).card

lemma more_hits {r r' : Family} (hr : r ⊆ r') (s : Family) : hits r' s ≤ hits r s :=
  card_le_card fun _ ha => mem_filter.mpr ⟨mem_univ _,hr.trans (mem_filter.mp ha).2⟩

lemma one_hit (x : Slot) (t : Family) : hits {x} t = t.card := by
  have e : (univ.filter fun a => ({x} : Family) ⊆ shift a t) = shift x t := by
    ext a
    simp [mem_shift,add_comm]
  rw [hits,e,shifted]

lemma hits_le {r t : Family} (hr : r.Nonempty) (ht : t ∈ pool) : hits r t ≤ 20 := by
  obtain ⟨x,hx⟩ := hr
  exact (more_hits (singleton_subset_iff.mpr hx) t).trans_eq
    ((one_hit x t).trans ((mem_pool _).mp ht))

lemma subset_shift (r t : Family) (a : Slot) : r ⊆ shift a t ↔ shift a r ⊆ t := by
  constructor
  · intro h x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_shift.mp (h hi)
  · exact fun h x hx => mem_shift.mpr (h (mem_image.mpr ⟨x,hx,rfl⟩))

end MIPStar.GapFormal.HalfGap.Incidence
end
