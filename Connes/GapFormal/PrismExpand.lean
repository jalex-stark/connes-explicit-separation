import Connes.GapFormal.PrismTickets

/-! Dinur/paper/costreuse.tex. Concatenate the lists and recover the
pair distribution by expanding an arbitrary function in indicators. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Prism
open Wire Signal Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 512
set_option synthInstance.maxSize 4096
open scoped Classical

/-- Sum an observable over distinct ordered slots in a list (sec:reuse). -/
def observe {A : Type} (w : Slot → A) (f : A → A → ℝ) :=
  ∑ i, ∑ j, if i = j then 0 else f (w i) (w j)

/-- Regroup the ordered slot sum by its two reported values (sec:reuse). -/
lemma expand (w : Row) (f : Survivor → Survivor → ℝ) :
    observe w f = ∑ x, ∑ y, off w x y*f x y := by
  unfold off observe
  simp only [Finset.sum_mul]
  simp_rw [sum_comm (s:=univ (α:=Survivor)) (t:=univ (α:=Slot))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · simp only [if_pos e,zero_mul,sum_const_zero]
  simp only [if_neg e,ite_mul,one_mul,zero_mul,ite_and]
  simp

namespace Tickets
variable (t : Tickets)

/-- Compute the weighted observable from the exact diagonal and off-diagonal counts (sec:reuse). -/
theorem expected (f : Survivor → Survivor → ℝ) :
    (∑ i, (t.w i:ℝ)*observe (t.L i) f) =
      ∑ x, ∑ y, (if x = y then 288 else 208)*f x y := by
  simp_rw [expand,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [← mul_assoc,← Finset.sum_mul,t.counts]

end Tickets
#print axioms expand
#print axioms Tickets.expected
end MIPStar.GapFormal.ScalePrice.Prism
