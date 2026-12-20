import Connes.GapFormal.PrismDesign

/-! Dinur/paper/costreuse.tex. Delete the last nine points of the
base block. All ordinary blocks lose at most one point. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Prism
open Wire Signal Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open scoped Classical

/-- The original block before shifting or translating (sec:reuse). -/
def home : Block := (0,0)
/-- All residues of a block before deletion (sec:reuse). -/
def full (b : Block) : Finset P := univ.image (entry b)
/-- The last nine positions of the original block (sec:reuse). -/
def dead := (Ici (3 : Slot)).image (entry home)
/-- Residues left after deleting the nine designated entries (sec:reuse). -/
abbrev Survivor := ↥(deadᶜ : Finset P)
/-- Number of deletions in a block (sec:reuse). -/
def lost (b : Block) := #(dead ∩ full b)
/-- Surviving residues in a block (sec:reuse). -/
def kept (b : Block) : Finset Survivor := univ.filter (fun x => x.val ∈ full b)

/-- Relate membership in the full set to the indexed construction (sec:reuse). -/
lemma full_iff (b : Block) (x : P) : x ∈ full b ↔ contains b x := by
  simp [full,contains]

/-- Identify deleted entries of a given block (sec:reuse). -/
lemma lost_iff (b : Block) (x : P) : x ∈ dead ∩ full b ↔ x ∈ dead ∧ contains b x := by
  rw [mem_inter,full_iff]

/-- Membership of a surviving residue is decided by the original block (sec:reuse). -/
lemma kept_iff (b : Block) (x : Survivor) : x ∈ kept b ↔ x.val ∈ full b := by
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

/-- Exactly nine distinct residues are deleted (sec:reuse). -/
lemma dead_card : #dead = 9 := by
  rw [dead,card_image_of_injective _ (inj home),Fin.card_Ici]
  rfl

/-- The surviving alphabet has size 2^18 (sec:reuse). -/
theorem survivor_card : Fintype.card Survivor = 262144 := by
  rw [Fintype.card_coe,card_compl,dead_card,ZMod.card]

/-- The remaining and deleted entries account for all twelve positions (sec:reuse). -/
lemma sizes (b : Block) : #(kept b) + lost b = 12 := by
  have he : (kept b).image Subtype.val = full b \ dead := by
    ext x
    rw [mem_image,mem_sdiff]
    constructor
    · rintro ⟨v,h,rfl⟩
      exact ⟨(kept_iff _ _).mp h,mem_compl.mp v.property⟩
    · rintro ⟨f,e⟩
      exact ⟨⟨x,mem_compl.mpr e⟩,(kept_iff _ _).mpr f,rfl⟩
  rw [← card_image_of_injective _ (Subtype.val_injective (p:=fun x => x ∈ deadᶜ)),he,lost,
    inter_comm,card_sdiff_add_card_inter,full,card_image_of_injective _ (inj b),
    card_univ,Fintype.card_fin]

/-- Every deletion belongs to the original block (sec:reuse). -/
lemma subset_home : dead ⊆ full home := image_mono _ (subset_univ _)

/-- Only the block containing all nine deleted points can lose two of them (sec:reuse). -/
lemma other_loss {b : Block} (e : b ≠ home) : lost b ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  by_contra ne
  obtain ⟨u,v⟩ := (lost_iff b x).mp hx
  obtain ⟨w,z⟩ := (lost_iff b y).mp hy
  exact e (same ne v z ((full_iff home x).mp (subset_home u))
    ((full_iff home y).mp (subset_home w)))

/-- The exceptional block loses exactly the nine prescribed entries (sec:reuse). -/
lemma home_loss : lost home = 9 := by
  rw [lost,inter_eq_left.mpr subset_home,dead_card]

/-- A block loses zero, one or all nine designated points (sec:reuse). -/
theorem losses (b : Block) : lost b = 0 ∨ lost b = 1 ∨ lost b = 9 := by
  by_cases e : b = home
  · subst b
    exact Or.inr (Or.inr home_loss)
  have m := other_loss e
  omega

#print axioms survivor_card
#print axioms sizes
#print axioms losses
end MIPStar.GapFormal.ScalePrice.Prism
