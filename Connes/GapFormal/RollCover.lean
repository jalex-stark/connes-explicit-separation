import Connes.GapFormal.RollLinear

/-! costtranscript.tex. Every backward charge is covered by an observed final or edge error. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Stage
open Signal (Draw)
open Wire Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Par" => (Draw.uniform F)
local notation "Keys" => (Draw.uniform (Report F))

namespace Rules
variable (s : Rules F G) (g : G)

/-- Indicator of a wrong node claim for a successful label (sec:sums). -/
def broken (i : Node) (z : Wide.V F) (g : G) (a : Chain F) := tag (s.bad g z a i)
/-- Final error indicator plus the sum of correcting edge indicators (sec:sums). -/
def track (z : Wide.V F) (g : G) (a : Chain F) :=
  s.broken (Fin.last 153) z g a+∑ j, s.winEdge j z g a
/-- Additional charge at the single stage preceding the starting node (sec:sums). -/
def bump (j : Step) (z : Wide.V F) (g : G) (a : Chain F) :=
  if s.start g = j.val+1 then s.flagged z g a else 0

variable (z : Wide.V F) (a : Chain F)

/-- The total indicator cost is nonnegative (sec:sums). -/
lemma track_nn : 0 ≤ s.track z g a :=
  add_nonneg (tag_nn _) (sum_nonneg fun _ _ => tag_nn _)

/-- A detected error contributes at least one unit (sec:sums). -/
lemma stop_track (h : s.stop g z a) : 1 ≤ s.track z g a := by
  rcases h with h|⟨j,h⟩
  · exact le_add_of_le_of_nonneg (show 1 ≤ s.broken (Fin.last 153) z g a by
      rw [broken,tag,if_pos h]) (sum_nonneg fun _ _ => tag_nn _)
  refine le_add_of_nonneg_of_le (tag_nn _) (le_trans ?_
    (single_le_sum (f:=fun j => s.winEdge j z g a) (fun _ _ => tag_nn _) (mem_univ j)))
  change 1 ≤ s.winEdge j z g a
  rw [winEdge,tag,if_pos h]

/-- Cover an event by detection or an exceptional degree drop (sec:sums). -/
lemma insured {p : Prop} (h : p → s.stop g z a ∨ s.lostHigh g z) :
    tag p ≤ s.track z g a+s.lost z g a := by
  rw [tag]
  split
  next k =>
    rcases h k with i|i
    · exact le_add_of_le_of_nonneg (s.stop_track g z a i) (tag_nn _)
    exact le_add_of_nonneg_of_le (s.track_nn g z a) (by rw [lost,tag,if_pos i])
  exact add_nonneg (s.track_nn g z a) (tag_nn _)

/-- The additional charge occurs at most once per flagged label (sec:sums). -/
lemma one_bump : ∑ j, s.bump j z g a ≤ s.flagged z g a := by
  by_cases h : 0 < s.start g
  · obtain ⟨j,_,k⟩ := s.latest g h
    rw [sum_eq_single j]
    · rw [bump,if_pos k]
    · intro i _ n
      have b : s.start g ≠ i.val+1 := fun e => n (Fin.ext (by omega))
      rw [bump,if_neg b]
    · simp
  have l (j : Step) : s.start g ≠ j.val+1 := by omega
  simp only [bump,if_neg (l _),sum_const_zero]
  exact tag_nn _

#print axioms insured
#print axioms one_bump
end Rules
end MIPStar.GapFormal.ScalePrice.First.Stage
