import Connes.GapFormal.PrismDelete

/-! Dinur/paper/costreuse.tex. Scale weights by 208. The required
diagonal in each block is 32 times its number of deletions, so the
diagonal sum reduces to nine applications of pair uniqueness. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Prism
open Wire Signal Finset
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open scoped Classical

/-- Count deletions by summing incidences with the nine removed points (sec:reuse). -/
lemma lost_sum (b : Block) : lost b = ∑ z ∈ dead, if z ∈ full b then 1 else 0 := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter]
  rfl

/-- A sum of indicators is at most the size of its index set (sec:reuse). -/
lemma via {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y)
    (r : Y → Prop) [DecidablePred r] (h : ∀ y, r y → ∃ t, f t = y) :
    (∑ y, if r y then 1 else 0 : ℕ) ≤ Fintype.card X := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,← card_univ]
  have e : univ.filter r ⊆ univ.image f := by
    intro y hy
    obtain ⟨t,ht⟩ := h y (mem_filter.mp hy).2
    exact mem_image.mpr ⟨t,mem_univ _,ht⟩
  exact (card_le_card e).trans card_image_le

/-- Each scale and slot determines one translation through the specified residue.
Distinct slots give distinct blocks at the same scale (sec:reuse). -/
lemma pencil_eq (z : P) : (∑ b, if z ∈ full b then 1 else 0 : ℕ) = 23832 := by
  let f : Cycle × Slot → Block := fun t => (t.1,z-unit^t.1.val*points t.2)
  have a (t) : entry (f t) t.2 = z := by simp [f,entry]
  have h : Function.Injective f := by
    intro i j e
    have k : entry (f i) j.2 = z := by rw [e]; exact a j
    have p : (f i).1 = (f j).1 := congrArg Prod.fst e
    exact Prod.ext p (inj (f i) ((a i).trans k.symm))
  have cover : univ.filter (fun b => z ∈ full b) = univ.image f := by
    ext b
    simp only [mem_filter,mem_image,Finset.mem_univ,true_and]
    constructor
    · intro hc
      obtain ⟨j,ej⟩ := (full_iff b z).mp hc
      refine ⟨(b.1,j),Prod.ext rfl ?_⟩
      change z - unit^b.1.val*points j = b.2
      exact sub_eq_of_eq_add ej.symm
    · rintro ⟨t,rfl⟩
      exact (full_iff (f t) z).mpr ⟨t.2,a t⟩
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,cover,card_image_of_injective _ h,
    card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

/-- At most 23,832 blocks contain a fixed residue (sec:reuse). -/
lemma pencil (z : P) : (∑ b, if z ∈ full b then 1 else 0 : ℕ) ≤ 23832 :=
  (pencil_eq z).le

/-- Count every incidence with a deleted point once, including the nine
incidences in the original block (sec:reuse). -/
theorem budget_eq : ∑ b, lost b = 214488 := by
  simp_rw [lost_sum]
  rw [sum_comm,sum_congr rfl (fun z _ => pencil_eq z),sum_const,dead_card,smul_eq_mul]

/-- The total number of incidences with deleted points is at most 214,488 (sec:reuse). -/
theorem budget : ∑ b, lost b ≤ 214488 := budget_eq.le

#print axioms pencil_eq
#print axioms budget_eq
#print axioms via
#print axioms pencil
#print axioms budget
end MIPStar.GapFormal.ScalePrice.Prism
