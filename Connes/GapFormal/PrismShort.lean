import Connes.GapFormal.PrismMake

/-! Dinur/paper/costreuse.tex. When one entry is missing, duplicate
each of the eleven survivors in turn. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Prism
open Wire Signal Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open scoped Classical

variable {S : Finset Survivor} {x y : Survivor}

/-- The chosen surviving entry contributes its weight once (sec:reuse). -/
lemma occurrence (hx : x ∈ S) (r : ℝ) : (∑ i : S, if i.val = x then r else 0) = r := by
  rw [sum_eq_single (⟨x,hx⟩ : S)]
  · exact if_pos rfl
  · exact fun i _ hi => if_neg fun e => hi (Subtype.ext e)
  · simp

/-- Duplicating each survivor in turn gives two diagonal pairs per entry (sec:reuse). -/
lemma shortened_diag (hx : x ∈ S) : ∑ i : S, charge (extra S i) x x = 2 := by
  refine (sum_congr rfl ?_).trans (occurrence hx 2)
  intro i _
  by_cases e : i.val = x <;> norm_num [charge,extra,basic,hx,e]

/-- Every distinct pair occurs thirteen times across the shortened lists (sec:reuse). -/
lemma shortened_pair (h : #S = 11) (hx : x ∈ S) (hy : y ∈ S) (e : x ≠ y) :
    ∑ i : S, charge (extra S i) x y = 13 := by
  have k (i : S) : charge (extra S i) x y =
      1+(if i.val = x then 1 else 0)+(if i.val = y then 1 else 0) := by
    by_cases a : i.val = x
    · have t : i.val ≠ y := by rwa [a]
      norm_num [charge,extra,basic,hx,hy,e,a,t]
    · by_cases t : i.val = y <;> norm_num [charge,extra,basic,hx,hy,e,e.symm,a,t]
  simp only [k,sum_add_distrib,occurrence hx,occurrence hy,sum_const,card_univ,
    Fintype.card_coe,h,nsmul_eq_mul]
  norm_num

/-- Duplicating a survivor never adds an absent entry (sec:reuse). -/
lemma absent (hx : x ∉ S) (i : S) : extra S i x = 0 := by
  have q : i.val ≠ x := fun e => hx (e ▸ i.property)
  simp [extra,basic,hx,q]

/-- One list for each choice of the survivor to be duplicated (sec:reuse). -/
theorem shortened_exact (h : #S = 11) : Listings S 1 11 := by
  apply make_exact (fun _ : S => 16) (extra S) (by rw [Fintype.card_coe,h]) (extra_sum h)
  intro a b
  rw [← Finset.mul_sum]
  by_cases ha : a ∈ S
  · by_cases e : a = b
    · subst b; rw [shortened_diag ha]; norm_num [target,ha]
    by_cases hb : b ∈ S
    · rw [shortened_pair h ha hb e]; norm_num [target,ha,hb,e]
    · simp [target,charge,e,hb,absent hb]
  · simp [target,charge,ha,absent ha]

/-- Weight the eleven possible duplications to realize a block with one deletion (sec:reuse). -/
theorem shortened (h : #S = 11) : Makes S 1 :=
  ⟨11,by decide,shortened_exact h⟩

#print axioms shortened_pair
#print axioms shortened
end MIPStar.GapFormal.ScalePrice.Prism
