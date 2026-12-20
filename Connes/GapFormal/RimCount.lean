import Connes.GapFormal.ShortLists

/-! costpacked.tex, sec:packed. Excluding overly large intersections. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

/-- Ambient set of 296 labels (sec:packed). -/
abbrev Label := Fin 296
/-- Index type of a 54-element diagonal (sec:packed). -/
abbrev Diag := Fin 54
/-- Index type for the required family of diagonals (sec:packed). -/
abbrev Index := Fin 476237004
/-- A subset of the ambient label set (sec:packed). -/
abbrev Places := Finset Label

/-- All possible assignments of slots to an index (sec:packed). -/
def pool : Finset Places := powersetCard 54 univ
/-- Candidate subsets sharing more than 29 elements with a given subset (sec:packed). -/
def heavy (s : Places) := pool.filter fun t => 29 < (s ∩ t).card

/-- The candidate pool consists of exactly the 54-element subsets (sec:packed). -/
lemma mem_pool (t : Places) : t ∈ pool ↔ t.card = 54 := by
  simp [pool]

/-- Count all candidate subsets (sec:packed). -/
lemma count : pool.card = Nat.choose 296 54 := by
  rw [pool,card_powersetCard,card_univ,Fintype.card_fin]

/-- Count candidate subsets avoiding one specified label (sec:packed). -/
lemma avoid (i : Label) :
    (pool.filter (fun t => i ∉ t)).card = Nat.choose 295 54 := by
  have h : pool.filter (fun t => i ∉ t) = powersetCard 54 (univ.erase i) := by
    ext t
    rw [mem_filter,mem_pool,mem_powersetCard,subset_erase]
    simp [and_comm]
  rw [h,card_powersetCard,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

/-- Class of candidates with a prescribed intersection size (sec:packed). -/
def part (s : Places) (i : ℕ) := pool.filter fun t => (s ∩ t).card = i

/-- Bound one class by choosing the common and remaining elements separately (sec:packed). -/
lemma part_count {s : Places} (hs : s ∈ pool) (i : ℕ) :
    (part s i).card ≤ Nat.choose 54 i * Nat.choose 242 (54-i) := by
  have h : (part s i).card ≤ ((powersetCard i s) ×ˢ (powersetCard (54-i) sᶜ)).card := by
    apply card_le_card_of_injOn (fun t => (s ∩ t,t \ s))
    · intro t ht
      change t ∈ part s i at ht
      change (s ∩ t,t \ s) ∈ (_ ×ˢ _ : Finset (Places × Places))
      obtain ⟨ht,hi⟩ := mem_filter.mp ht
      have eq := card_sdiff_add_card_inter t s
      rw [inter_comm t,hi,(mem_pool t).mp ht] at eq
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left,hi⟩,
        mem_powersetCard.mpr ⟨fun j hj => mem_compl.mpr (mem_sdiff.mp hj).2,
          show (t \ s).card = 54-i by omega⟩⟩
    · intro a _ b _ he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      ext j
      have e₁ := Finset.ext_iff.mp h₁ j
      have e₂ := Finset.ext_iff.mp h₂ j
      simp only [mem_inter,mem_sdiff] at e₁ e₂
      by_cases hk : j ∈ s
      · simpa only [hk,true_and] using e₁
      · simpa only [hk,and_true,not_false_eq_true] using e₂
  rw [card_product,card_powersetCard,card_powersetCard,card_compl,Fintype.card_fin,
    (mem_pool _).mp hs] at h
  exact h

/-- Sum the intersection counts from 30 through 54 (sec:packed). -/
lemma heavy_le {s : Places} (hs : s ∈ pool) :
    (heavy s).card ≤ ∑ i ∈ range 25, Nat.choose 54 (30+i)*Nat.choose 242 (54-(30+i)) := by
  have h : heavy s ⊆ (range 25).biUnion (fun i => part s (30+i)) := by
    intro t ht
    obtain ⟨ht,k⟩ := mem_filter.mp ht
    have a := card_le_card (inter_subset_left (s₁:=s) (s₂:=t))
    rw [(mem_pool _).mp hs] at a
    exact mem_biUnion.mpr ⟨(s ∩ t).card-30,mem_range.mpr (by omega),
      mem_filter.mpr ⟨ht,by omega⟩⟩
  exact (card_le_card h).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => part_count hs _))

#print axioms avoid
#print axioms heavy_le
end MIPStar.GapFormal.ScalePrice.Incidence
