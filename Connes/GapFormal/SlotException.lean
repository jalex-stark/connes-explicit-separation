import Connes.GapFormal.SlotRank

/-! costfirst.tex. The first-four-coordinate rank exceptions under the uniform law. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Slot
open Signal (Draw)
open Arc Stage Finset
open Wide (V Answer Lines through readAt Outcome)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A B Z : Type} [Field F] [Fintype F]
local notation "U" => Draw.uniform


local notation "Pts" => (Draw.uniform (V F))
/-- Probability of one fixed four-coordinate projection (sec:intermediate). -/
def tiny : ℝ := 1/262144^4
/-- Upper bound on membership in a given one-dimensional span (sec:intermediate). -/
def thin : ℝ := 1/262144^3

/-- The projected direction is uniform over four field elements (sec:intermediate). -/
lemma coordinate (q : Fintype.card F = 2^18) (b : Fin 4 → F) :
    (Pts).E (fun y => Stage.tag (head y = b)) = tiny := by
  have h : Function.Surjective (head (F:=F)) := by
    intro z
    exact ⟨Function.extend four z 0,funext fun i => four.injective.extend_apply _ _ i⟩
  rw [Lists.push head (fun _ _ => rfl) h (fun a => Stage.tag (a = b))]
  have w (a : Fin 4 → F) : Stage.tag (a = b) = if a = b then 1 else 0 := by
    by_cases k : a = b <;> simp [Stage.tag,k]
  simp [w,Draw.uniform,Draw.E,q,tiny]
  norm_num

/-- Compute the probability of failing the single direction check (sec:intermediate). -/
theorem exceptional (q : Fintype.card F = 2^18) :
    (Pts).E (fun x => Stage.tag (¬regular x)) = tiny := by
  simpa [regular] using coordinate q (0 : Fin 4 → F)

/-- Bound the probability that the second projection lies in the first span (sec:intermediate). -/
lemma in_span (q : Fintype.card F = 2^18) (x : V F) :
    (Pts).E (fun y => Stage.tag (∃ c : F, head y = c • head x)) ≤ thin := by
  have k (y : V F) : Stage.tag (∃ c : F, head y = c • head x) ≤
      ∑ c : F, Stage.tag (head y = c • head x) := by
    by_cases h : ∃ c : F, head y = c • head x
    · obtain ⟨c,l⟩ := h
      exact (Stage.tag_le fun _ => l).trans
        (single_le_sum (f:=fun t : F => Stage.tag (head y = t • head x))
          (fun _ _ => tag_nn _) (mem_univ c))
    rw [Stage.tag,if_neg h]
    exact sum_nonneg fun _ _ => tag_nn _
  refine ((Pts).mono k).trans ?_
  rw [Draw.sum]
  simp only [coordinate q,sum_const,card_univ,nsmul_eq_mul,q]
  norm_num [thin,tiny]

/-- Bound the total exception probability for a pair of directions (sec:intermediate). -/
theorem parallel_bound (q : Fintype.card F = 2^18) :
    (Pts).E (fun x => (Pts).E fun y => Stage.tag (¬independent x y)) ≤ tiny+thin := by
  rw [← exceptional q,← (Pts).const thin,← Draw.add]
  refine (Pts).mono fun x => ?_
  have i (y : V F) : Stage.tag (¬independent x y) ≤
      Stage.tag (¬regular x)+Stage.tag (∃ c : F, head y = c • head x) := by
    by_cases a : regular x
    · by_cases k : ∃ c : F, head y = c • head x <;> simp [independent,Stage.tag,a,k]
    simp [independent,Stage.tag,a]
    split <;> norm_num
  have h := (Pts).mono i
  rw [Draw.add,Draw.const] at h
  exact h.trans (add_le_add_right (in_span q x) _)

#print axioms exceptional
#print axioms parallel_bound
end MIPStar.GapFormal.ScalePrice.First.Slot
