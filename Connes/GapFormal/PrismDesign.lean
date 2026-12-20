import Connes.GapFormal.PrismDifferences

/-! Dinur/paper/costreuse.tex. Every two different residues determine
a single block. Recover the cycle first, then the translation. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Prism
open Wire Signal Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- A multiplicative shift and a translation of the base block (sec:reuse). -/
abbrev Block := Cycle × P
/-- Ordered pairs of distinct elements of a finite alphabet (sec:reuse). -/
abbrev Pairs (X : Type) [Fintype X] [DecidableEq X] := ↥(univ : Finset X).offDiag

/-- Residue at a specified position in a shifted block (sec:reuse). -/
def entry (b : Block) (i : Slot) := b.2 + unit^b.1.val*points i
/-- The residue occurs at some position of the block (sec:reuse). -/
def contains (b : Block) (x : P) := ∃ i, entry b i = x

/-- Subtracting two entries removes the translation (sec:reuse). -/
lemma sub (b : Block) (i j : Slot) :
    entry b i-entry b j = unit^b.1.val*diff i j := by
  simp only [entry,diff,mul_sub,add_sub_add_left_eq_sub]

/-- Every block has twelve distinct entries (sec:reuse). -/
lemma inj (b : Block) : Function.Injective (entry b) := by
  intro i j e
  have m := sub_eq_zero.mpr e
  rw [sub] at m
  by_contra h
  exact mul_ne_zero (pow_ne_zero _ (by decide : unit ≠ 0)) (distinct i j h) m

/-- Two distinct shared residues force the blocks to coincide (sec:reuse). -/
lemma same {a b : Block} {x y : P} (h : x ≠ y)
    (ax : contains a x) (ay : contains a y) (bx : contains b x) (by' : contains b y) :
    a = b := by
  obtain ⟨i,rfl⟩ := ax
  obtain ⟨j,rfl⟩ := ay
  obtain ⟨k,u⟩ := bx
  obtain ⟨l,v⟩ := by'
  have e := congrArg₂ (· - ·) u v
  dsimp only at e
  rw [sub,sub] at e
  obtain ⟨m,rfl,rfl⟩ := recover (fun t => h (u.symm.trans
    ((congrArg _ t).trans v))) (fun t => h (congrArg _ t)) e
  unfold entry at u
  rw [m] at u
  exact Prod.ext m.symm (add_right_cancel u.symm)

/-- The coordinates of an off-diagonal pair differ (sec:reuse). -/
lemma different_pair {X : Type} [Fintype X] [DecidableEq X] (v : Pairs X) :
    v.val.1 ≠ v.val.2 := (mem_offDiag.mp v.property).2.2

/-- Map a block and an ordered pair of slots to the corresponding residue pair (sec:reuse). -/
def project (a : Block × Pairs Slot) : Pairs P :=
  ⟨(entry a.1 a.2.val.1,entry a.1 a.2.val.2),
    mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(inj a.1).ne (different_pair _)⟩⟩

/-- The two selected residues determine both the block and the slots (sec:reuse). -/
lemma one_to_one : Function.Injective project := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have u : entry a i.val.1 = entry b j.val.1 := congrArg (fun v => v.val.1) h
  have v : entry a i.val.2 = entry b j.val.2 := congrArg (fun v => v.val.2) h
  have m := same (a:=a) (b:=b) ((inj b).ne (different_pair j))
    ⟨_,u⟩ ⟨_,v⟩ ⟨_,rfl⟩ ⟨_,rfl⟩
  subst b
  exact Prod.ext rfl (Subtype.ext (Prod.ext (inj a u) (inj a v)))

/-- Exact number of blocks before deletion (sec:reuse). -/
lemma size : Fintype.card Block = 520635858 := by
  rw [Fintype.card_prod,Fintype.card_fin,ZMod.card]

/-- Every ordered pair of distinct residues is covered (sec:reuse). -/
theorem onto : Function.Surjective project := by
  apply Function.Bijective.surjective
  refine (Fintype.bijective_iff_injective_and_card project).mpr ⟨one_to_one,?_⟩
  simp only [Pairs,Fintype.card_prod,Fintype.card_coe,offDiag_card,card_univ,
    Fintype.card_fin,ZMod.card]

/-- Any two distinct residues occur together in exactly one block (sec:reuse). -/
theorem meet {x y : P} (h : x ≠ y) : ∃! b : Block, contains b x ∧ contains b y := by
  obtain ⟨⟨a,i⟩,e⟩ := onto ⟨(x,y),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,h⟩⟩
  have ax : contains a x := ⟨i.val.1,congrArg (fun t => t.val.1) e⟩
  have ay : contains a y := ⟨i.val.2,congrArg (fun t => t.val.2) e⟩
  exact ⟨a,⟨ax,ay⟩,fun b hb => same h hb.1 hb.2 ax ay⟩

#print axioms inj
#print axioms same
#print axioms onto
#print axioms meet
end MIPStar.GapFormal.ScalePrice.Prism
