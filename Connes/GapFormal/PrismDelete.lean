import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.NormNum.Prime

/-! Dinur/paper/costreuse.tex, the 29-bit list. Use representatives
10^(6i), 0 ≤ i < 1986. Check their distinctness on the 22nd powers
of differences directly. These representatives merely reorder and
renormalize the same blocks (sec:reuse). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Prism
open Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Auxiliary residue field for the twelve-point block construction. -/
abbrev P := ZMod 262153
/-- One of the twelve positions of a block. -/
abbrev Slot := Fin 12
/-- Index of one of the 1,986 multiplicative shifts. -/
abbrev Cycle := Fin 1986

/-- Verify primality of the auxiliary modulus. -/
lemma prime : Nat.Prime 262153 := by norm_num
/-- Supply the primality proof for the residue field. -/
scoped instance : Fact (Nat.Prime 262153) := ⟨prime⟩

/-- Residue of ten to the sixth power used to dilate the base block. -/
def unit : P := 213541
/-- Image of the dilation multiplier under the twenty-second power. -/
def turn : P := 65751

/-- One dilation acts on colors by the chosen multiplier. -/
lemma relation : unit^22 = turn := by decide +kernel
/-- The color multiplier returns to one after 1,986 steps. -/
lemma period : turn^1986 = 1 := by decide +kernel

/-- The only prime divisors of the candidate period are two, three and 331. -/
lemma divisors {p : ℕ} (hp : p.Prime) (e : p ∣ 1986) : p = 2 ∨ p = 3 ∨ p = 331 := by
  rw [show 1986 = 2*(3*331) by decide,hp.dvd_mul,hp.dvd_mul] at e
  rcases e with e|e|e
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp e)
  · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp e))
  · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp e))

/-- The color multiplier has exact order 1,986. -/
theorem order : orderOf turn = 1986 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) period ?_
  intro p hp h
  rcases divisors hp h with rfl|rfl|rfl <;> decide +kernel

/-- Distinct cycle indices give distinct powers of the color multiplier. -/
theorem different {i j : Cycle} (e : turn^i.val = turn^j.val) : i = j := by
  have h : IsOfFinOrder turn := isOfFinOrder_iff_pow_eq_one.mpr ⟨1986,by decide,period⟩
  have k := h.pow_inj_mod.mp e
  rw [order,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at k
  exact Fin.ext k

/-! Dinur/paper/costreuse.tex. The twelve base residues in increasing
order. The 132 differences are distinct, and their 22nd powers belong
to six classes that remain distinct after raising to 1986 (sec:reuse). -/

/-- Twelve fixed residues in the base block. -/
def points : Slot → P :=
  ![0,1,38128,59398,67330,105999,123325,156064,159392,172574,179224,249330]
/-- Oriented difference between two base positions. -/
def diff (i j : Slot) := points i - points j

/-- Distinct positions have nonzero difference. -/
lemma distinct : ∀ i j : Slot, i ≠ j → diff i j ≠ 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- An ordered nonzero difference determines both base positions. -/
lemma unique : ∀ i j k l : Slot, i ≠ j → diff i j = diff k l → i = k ∧ j = l := by
  decide +kernel

/-- Six classes for the twenty-second powers of the ordered differences. -/
def color : Fin 6 → P := ![1,34025,59621,64131,174640,244319]
/-- Enumerate the six possible classes of every nonzero ordered difference. -/
lemma covers : ∀ i j : Slot, i ≠ j → ∃ r : Fin 6, diff i j^22 = color r := by
  decide +kernel

/-- Raising to the cycle length distinguishes the classes. -/
lemma separate : ∀ i j : Fin 6, color i^1986 = color j^1986 → i = j := by
  decide +kernel

/-- A dilation shifts the powered difference by the corresponding cycle multiplier. -/
lemma rotate (x : P) (a : Cycle) : (unit^a.val*x)^22 = turn^a.val*x^22 := by
  rw [mul_pow,pow_right_comm,relation]

/-- A dilated nonzero difference determines the cycle and both positions. -/
theorem recover {a b : Cycle} {i j k l : Slot} (u : i ≠ j) (v : k ≠ l)
    (h : unit^a.val*diff i j = unit^b.val*diff k l) :
    a = b ∧ i = k ∧ j = l := by
  obtain ⟨r,hr⟩ := covers i j u
  obtain ⟨s,hs⟩ := covers k l v
  have e := congrArg (fun x => x^22) h
  dsimp only at e
  rw [rotate,rotate,hr,hs] at e
  have f := congrArg (fun x => x^1986) e
  dsimp only at f
  rw [mul_pow,mul_pow,pow_right_comm turn a.val 1986,pow_right_comm turn b.val 1986,
    period,one_pow,one_pow,
    one_mul,one_mul] at f
  have r_eq := separate r s f
  subst s
  have z : color r ≠ 0 := hr ▸ pow_ne_zero 22 (distinct i j u)
  have m := different (mul_right_cancel₀ z e)
  subst b
  exact ⟨rfl,unique i j k l u (mul_left_cancel₀ (pow_ne_zero _ (by decide : unit ≠ 0)) h)⟩

/-! Every two different residues determine
a single block. Recover the cycle first, then the translation (sec:reuse). -/

/-- A multiplicative shift and a translation of the base block. -/
abbrev Block := Cycle × P
/-- Ordered pairs of distinct elements of a finite alphabet. -/
abbrev Pairs (X : Type) [Fintype X] [DecidableEq X] := ↥(univ : Finset X).offDiag

/-- Residue at a specified position in a shifted block. -/
def entry (b : Block) (i : Slot) := b.2 + unit^b.1.val*points i
/-- The residue occurs at some position of the block. -/
def contains (b : Block) (x : P) := ∃ i, entry b i = x

/-- Subtracting two entries removes the translation. -/
lemma sub (b : Block) (i j : Slot) :
    entry b i-entry b j = unit^b.1.val*diff i j := by
  simp only [entry,diff,mul_sub,add_sub_add_left_eq_sub]

/-- Every block has twelve distinct entries. -/
lemma inj (b : Block) : Function.Injective (entry b) := by
  intro i j e
  have m := sub_eq_zero.mpr e
  rw [sub] at m
  by_contra h
  exact mul_ne_zero (pow_ne_zero _ (by decide : unit ≠ 0)) (distinct i j h) m

/-- Two distinct shared residues force the blocks to coincide. -/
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

/-- The coordinates of an off-diagonal pair differ. -/
lemma different_pair {X : Type} [Fintype X] [DecidableEq X] (v : Pairs X) :
    v.val.1 ≠ v.val.2 := (mem_offDiag.mp v.property).2.2

/-- Map a block and an ordered pair of slots to the corresponding residue pair. -/
def project (a : Block × Pairs Slot) : Pairs P :=
  ⟨(entry a.1 a.2.val.1,entry a.1 a.2.val.2),
    mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(inj a.1).ne (different_pair _)⟩⟩

/-- The two selected residues determine both the block and the slots. -/
lemma one_to_one : Function.Injective project := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have u : entry a i.val.1 = entry b j.val.1 := congrArg (fun v => v.val.1) h
  have v : entry a i.val.2 = entry b j.val.2 := congrArg (fun v => v.val.2) h
  have m := same (a:=a) (b:=b) ((inj b).ne (different_pair j))
    ⟨_,u⟩ ⟨_,v⟩ ⟨_,rfl⟩ ⟨_,rfl⟩
  subst b
  exact Prod.ext rfl (Subtype.ext (Prod.ext (inj a u) (inj a v)))

/-- Exact number of blocks before deletion. -/
lemma size : Fintype.card Block = 520635858 := by
  rw [Fintype.card_prod,Fintype.card_fin,ZMod.card]

/-- Every ordered pair of distinct residues is covered. -/
theorem onto : Function.Surjective project := by
  apply Function.Bijective.surjective
  refine (Fintype.bijective_iff_injective_and_card project).mpr ⟨one_to_one,?_⟩
  simp only [Pairs,Fintype.card_prod,Fintype.card_coe,offDiag_card,card_univ,
    Fintype.card_fin,ZMod.card]

/-- Any two distinct residues occur together in exactly one block. -/
theorem meet {x y : P} (h : x ≠ y) : ∃! b : Block, contains b x ∧ contains b y := by
  obtain ⟨⟨a,i⟩,e⟩ := onto ⟨(x,y),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,h⟩⟩
  have ax : contains a x := ⟨i.val.1,congrArg (fun t => t.val.1) e⟩
  have ay : contains a y := ⟨i.val.2,congrArg (fun t => t.val.2) e⟩
  exact ⟨a,⟨ax,ay⟩,fun b hb => same h hb.1 hb.2 ax ay⟩

/-! Delete the last nine points of the
base block. All ordinary blocks lose at most one point (sec:reuse). -/
open scoped Classical

/-- The original block before shifting or translating. -/
def home : Block := (0,0)
/-- All residues of a block before deletion. -/
def full (b : Block) : Finset P := univ.image (entry b)
/-- The last nine positions of the original block. -/
def dead := (Ici (3 : Slot)).image (entry home)
/-- Residues left after deleting the nine designated entries. -/
abbrev Survivor := ↥(deadᶜ : Finset P)
/-- Number of deletions in a block. -/
def lost (b : Block) := #(dead ∩ full b)
/-- Surviving residues in a block. -/
def kept (b : Block) : Finset Survivor := univ.filter (fun x => x.val ∈ full b)

/-- Relate membership in the full set to the indexed construction. -/
lemma full_iff (b : Block) (x : P) : x ∈ full b ↔ contains b x := by
  simp [full,contains]

/-- Identify deleted entries of a given block. -/
lemma lost_iff (b : Block) (x : P) : x ∈ dead ∩ full b ↔ x ∈ dead ∧ contains b x := by
  rw [mem_inter,full_iff]

/-- Membership of a surviving residue is decided by the original block. -/
lemma kept_iff (b : Block) (x : Survivor) : x ∈ kept b ↔ x.val ∈ full b := by
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

/-- Exactly nine distinct residues are deleted. -/
lemma dead_card : #dead = 9 := by
  rw [dead,card_image_of_injective _ (inj home),Fin.card_Ici]
  rfl

/-- The surviving alphabet has size 2^18. -/
theorem survivor_card : Fintype.card Survivor = 262144 := by
  rw [Fintype.card_coe,card_compl,dead_card,ZMod.card]

/-- The remaining and deleted entries account for all twelve positions. -/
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

/-- Every deletion belongs to the original block. -/
lemma subset_home : dead ⊆ full home := image_mono _ (subset_univ _)

/-- Only the block containing all nine deleted points can lose two of them. -/
lemma other_loss {b : Block} (e : b ≠ home) : lost b ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  by_contra ne
  obtain ⟨u,v⟩ := (lost_iff b x).mp hx
  obtain ⟨w,z⟩ := (lost_iff b y).mp hy
  exact e (same ne v z ((full_iff home x).mp (subset_home u))
    ((full_iff home y).mp (subset_home w)))

/-- The exceptional block loses exactly the nine prescribed entries. -/
lemma home_loss : lost home = 9 := by
  rw [lost,inter_eq_left.mpr subset_home,dead_card]

/-- A block loses zero, one or all nine designated points. -/
theorem losses (b : Block) : lost b = 0 ∨ lost b = 1 ∨ lost b = 9 := by
  by_cases e : b = home
  · subst b
    exact Or.inr (Or.inr home_loss)
  have m := other_loss e
  omega

end MIPStar.GapFormal.ScalePrice.Prism
