import Connes.GapFormal.CapacityCount

/-! Dinur/paper/costdirections.tex eq:capacity. Use the first colors
at even indices and the last ones at odd indices. This fixed choice
partitions each admissible vector into fourteen nonadjacent sets. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

namespace Adjacent
/-- Allowed exponent vector for an eighteen-variable label (eq:capacity). -/
abbrev Exponent := Words 18 14

/-- Reverse the order of the fourteen layer indices at odd positions (eq:capacity). -/
def rank (i : Fin 18) (k : Fin 14) : ℕ :=
  if i.val % 2 = 0 then k.val else 13-k.val

/-- Positions using the selected factor in the decomposition of an exponent (eq:capacity). -/
def layer (a : Exponent) (k : Fin 14) := univ.filter fun i => rank i k < (a.val i).val

/-- No two consecutive indices occur in the selected set (eq:capacity). -/
def Sparse (S : Finset (Fin 18)) := ∀ i ∈ S, ∀ j ∈ S, i.val+1 ≠ j.val

/-- Alternating from opposite ends prevents adjacent entries in a layer (eq:capacity). -/
lemma sparse (a : Exponent) (k) : Sparse (layer a k) := by
  intro i hi j hj h
  have e := a.property.2 i j h
  have x := (mem_filter.mp hi).2
  have y := (mem_filter.mp hj).2
  unfold rank at x y
  split at x <;> split at y <;> omega

/-- Each coordinate appears in exactly as many layers as its exponent (eq:capacity). -/
lemma amount (a : Exponent) (i) : #{k : Fin 14 | i ∈ layer a k} = (a.val i).val := by
  conv_rhs => rw [← card_range (a.val i).val]
  apply card_bij (fun k _ => rank i k)
  · intro k h
    exact mem_range.mpr (mem_filter.mp (mem_filter.mp h).2).2
  · intro k _ l _ e
    unfold rank at e
    split at e <;> omega
  · intro j hj
    have h := mem_range.mp hj
    let k : Fin 14 := ⟨if i.val%2 = 0 then j else 13-j,by split <;> omega⟩
    have e : rank i k = j := by unfold rank k; split <;> simp_all; omega
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,e ▸ h⟩⟩,e⟩

/-- Group the layer products to recover the original monomial (eq:capacity). -/
theorem product (a : Exponent) (x : Point F) :
    (∏ k, ∏ i ∈ layer a k, x i) = ∏ i, x i^(a.val i).val := by
  have e (k) : (∏ i ∈ layer a k, x i) = ∏ i, if i ∈ layer a k then x i else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [e]
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_filter,prod_const,amount]

/-- Regroup the squared-index weights by coordinate (eq:capacity). -/
theorem weight (a : Exponent) :
    (∑ k, ∑ i ∈ layer a k, i.val^2) = ∑ i, (a.val i).val*i.val^2 := by
  have e (k) : (∑ i ∈ layer a k, i.val^2) = ∑ i, if i ∈ layer a k then i.val^2 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul,amount]

end Adjacent
#print axioms Adjacent.sparse
#print axioms Adjacent.amount
#print axioms Adjacent.product
#print axioms Adjacent.weight
end MIPStar.GapFormal.ScalePrice.Codes
