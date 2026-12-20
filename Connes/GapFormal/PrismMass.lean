import Connes.GapFormal.PrismExpand

/-! Dinur/paper/costreuse.tex. Total ticket count and the normalized
law on the lists. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Prism
open Wire Signal Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 512
set_option synthInstance.maxSize 4096
open scoped Classical

/-- Each entry occurs eleven times as the first slot of a distinct ordered pair (sec:reuse). -/
lemma observe_left {A : Type} (w : Slot → A) (f : A → ℝ) :
    observe w (fun x _ => f x) = 11*(∑ i, f (w i)) := by
  rw [observe,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have e (j : Slot) : (if i = j then 0 else f (w i)) =
      f (w i) - if i = j then f (w i) else 0 := by split <;> simp
  simp only [e,sum_sub_distrib,sum_const,sum_ite_eq,mem_univ,if_true,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Weight of the independent uniform component of the distinct-slot law (sec:reuse). -/
def factor : ℝ := 3407872/3407877

namespace Tickets
variable (t : Tickets)

/-- Split the weighted sum into a uniform term and a diagonal correction (sec:reuse). -/
theorem expanded (f : Survivor → Survivor → ℝ) :
    (∑ i, (t.w i:ℝ)*observe (t.L i) f) =
      208*(∑ x, ∑ y, f x y)+80*(∑ x, f x x) := by
  rw [t.expected]
  have e (x y : Survivor) : (if x = y then 288 else 208)*f x y =
      208*f x y + if x = y then 80*f x y else 0 := by split <;> ring
  simp only [e,sum_add_distrib,sum_ite_eq,mem_univ,if_true,Finset.mul_sum]

/-- The total integer weight of the chosen list family is fixed (sec:reuse). -/
lemma total : (∑ i, (t.w i:ℝ)) = 108285394944 := by
  have h := t.expanded (fun _ _ => 1)
  have u (w : Row) : observe w (fun _ _ => 1) = 132 := by
    rw [observe_left w (fun _ => 1),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  simp only [u,← Finset.sum_mul,sum_const,card_univ,survivor_card,nsmul_eq_mul,Nat.cast_ofNat] at h
  linarith only [h]

/-- Draw a list with probability proportional to its ticket weight (sec:reuse). -/
def law : Draw t.T where
  w i := (t.w i:ℝ)/108285394944
  pos _ := by positivity
  total := by rw [← sum_div,t.total]; norm_num

/-- The normalized list draw has rational weights (sec:reuse). -/
theorem odds : FiniteOdds t.law :=
  fun i => ⟨t.w i,108285394944,by decide,by simp only [law,Nat.cast_ofNat]⟩

end Tickets
#print axioms Tickets.expanded
#print axioms Tickets.total
#print axioms Tickets.odds
end MIPStar.GapFormal.ScalePrice.Prism
