import Connes.GapFormal.PrismShort

/-! Dinur/paper/costreuse.tex. The exceptional block uses one list
with four copies each, and three constant lists. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Prism
open Wire Signal Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open scoped Classical

variable (S : Finset Survivor)
/-- Balanced and constant histograms for the three surviving entries (sec:reuse). -/
def special : Option S → Values
  | none => fun x => 4*basic S x
  | some i => fun x => if i.val = x then 12 else 0

/-- Give the balanced list weight thirteen and each constant list weight one (sec:reuse). -/
def howMany : Option S → ℕ
  | none => 13
  | some _ => 1

/-- Each exceptional histogram fills twelve slots (sec:reuse). -/
lemma special_sum (h : #S = 3) (i : Option S) : ∑ x, special S i x = 12 := by
  cases i with
  | none => simp only [special,← Finset.mul_sum,basic_sum,h]; rfl
  | some i => simp [special]

/-- The constant lists contribute 132 ordered pairs at each surviving diagonal entry (sec:reuse). -/
lemma constant_sum (x y : Survivor) :
    (∑ i : S, (howMany S (some i):ℝ)*charge (special S (some i)) x y) =
      if x = y ∧ x ∈ S then 132 else 0 := by
  by_cases e : x = y
  · subst y
    by_cases a : x ∈ S
    · rw [if_pos ⟨rfl,a⟩]
      refine (sum_congr rfl ?_).trans (occurrence a 132)
      intro i _
      by_cases t : i.val = x <;> norm_num [charge,special,howMany,t]
    have k (i : S) : i.val ≠ x := fun h => a (h ▸ i.property)
    simp only [charge,special,k,if_false,Nat.cast_zero,sub_zero,mul_zero,
      if_true,sum_const_zero,a,and_false]
  rw [if_neg (fun h => e h.1)]
  refine sum_eq_zero fun i _ => ?_
  by_cases a : i.val = x <;> simp [charge,special,a,e]

/-- The special list and three constant lists are the only four entries needed
for the home block (sec:reuse). -/
theorem triple_exact (h : #S = 3) : Listings S 9 4 := by
  apply make_exact (howMany S) (special S)
    (by rw [Fintype.card_option,Fintype.card_coe,h]) (special_sum S h)
  intro x y
  rw [Fintype.sum_option,constant_sum]
  by_cases e : x = y
  · subst y
    by_cases a : x ∈ S <;> norm_num [special,howMany,charge,target,basic,a]
  by_cases a : x ∈ S <;> by_cases b : y ∈ S <;>
    norm_num [special,howMany,charge,target,basic,a,b,e]

/-- Realize the exceptional block by the balanced and three constant lists (sec:reuse). -/
theorem triple (h : #S = 3) : Makes S 9 := ⟨4,by decide,triple_exact S h⟩

/-- The three block sizes in sec:reuse contribute one, eleven or four lists. -/
def listCount (d : ℕ) := if d = 9 then 4 else 1+10*d

/-- Construct the lists with the exact count for the number of deletions (sec:reuse). -/
theorem lists_exact (b : Block) : Listings (kept b) (lost b) (listCount (lost b)) := by
  have k := sizes b
  rcases losses b with h|h|h <;> rw [h]
  · exact intact_exact (by omega)
  · exact shortened_exact (by omega)
  · exact triple_exact _ (by omega)

/-- Choose a weighted list realization after any allowed number of deletions (sec:reuse). -/
theorem local_lists (b : Block) : Makes (kept b) (lost b) := by
  have k := sizes b
  rcases losses b with h|h|h <;> rw [h]
  · exact intact (by omega)
  · exact shortened (by omega)
  · exact triple _ (by omega)

#print axioms lists_exact
#print axioms triple
#print axioms local_lists
end MIPStar.GapFormal.ScalePrice.Prism
