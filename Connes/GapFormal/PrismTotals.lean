import Connes.GapFormal.PrismPencil

/-! Dinur/paper/costreuse.tex. Scale weights by 208. The required
diagonal in each block is 32 times its number of deletions, so the
diagonal sum reduces to nine applications of pair uniqueness. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Prism
open Wire Signal Finset
set_option maxHeartbeats 300000
set_option maxRecDepth 512
set_option synthInstance.maxSize 4096
open scoped Classical

/-- Each distinct pair contributes the weight of its unique common block (sec:reuse). -/
lemma twice {x y : P} (h : x ≠ y) (r : ℝ) :
    (∑ b, if x ∈ full b ∧ y ∈ full b then r else 0) = r := by
  obtain ⟨b,⟨u,v⟩,w⟩ := meet h
  rw [sum_eq_single b]
  · exact if_pos ⟨(full_iff _ _).mpr u,(full_iff _ _).mpr v⟩
  · intro a _ ha
    exact if_neg (fun m => ha (w a ⟨(full_iff _ _).mp m.1,(full_iff _ _).mp m.2⟩))
  · simp

/-- Desired ordered-pair weight of a block after deletion (sec:reuse). -/
def target (s : Finset Survivor) (d : ℕ) (x y : Survivor) : ℝ :=
  if x = y then if x ∈ s then 32*d else 0
  else if x ∈ s ∧ y ∈ s then 208 else 0

/-- A surviving residue receives diagonal weight 288 across all blocks (sec:reuse). -/
lemma diagonal (x : Survivor) : (∑ b, if x ∈ kept b then 32*(lost b : ℝ) else 0) = 288 := by
  have eq (b) : (if x ∈ kept b then 32*(lost b : ℝ) else 0) =
      ∑ z ∈ dead, if x.val ∈ full b ∧ z ∈ full b then (32:ℝ) else 0 := by
    simp only [kept_iff,lost_sum]
    by_cases e : x.val ∈ full b
    · simp only [e,if_true,true_and,Nat.cast_sum,Nat.cast_ite, Nat.cast_one,Nat.cast_zero,
        Finset.mul_sum,mul_ite,mul_one,mul_zero]
    · simp only [e,if_false,false_and,sum_const_zero]
  simp_rw [eq]
  rw [sum_comm]
  have m (z) (hz : z ∈ dead) : x.val ≠ z := by
    rintro rfl; exact mem_compl.mp x.property hz
  rw [sum_congr rfl (fun z hz => twice (m z hz) 32),sum_const,dead_card]
  norm_num

/-- Summing the block targets gives 288 on the diagonal and 208 elsewhere (sec:reuse). -/
theorem aggregate (x y : Survivor) :
    (∑ b, target (kept b) (lost b) x y) = if x = y then 288 else 208 := by
  by_cases e : x = y
  · simpa only [e,target,if_true] using diagonal y
  simp only [target,if_neg e,kept_iff]
  exact twice (Subtype.val_injective.ne e) _

#print axioms aggregate
end MIPStar.GapFormal.ScalePrice.Prism
