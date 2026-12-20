import Connes.GapFormal.PrismMass

/-! Dinur/paper/costreuse.tex. The exact law is a convex combination
of the uniform product and the uniform diagonal. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Prism
open Wire Signal Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 512
set_option synthInstance.maxSize 4096
open scoped Classical

/-- Obtain a surviving index from the exact positive count (sec:reuse). -/
scoped instance : Nonempty Survivor := Fintype.card_pos_iff.mp (by rw [survivor_card]; decide)

/-- Average over the 132 ordered pairs of distinct positions (sec:reuse). -/
def pair {A : Type} (w : Slot → A) (f : A → A → ℝ) := observe w f/132

namespace Tickets
variable (t : Tickets)

/-- Compute the two-entry law as a mixture of the uniform product and diagonal (sec:reuse). -/
theorem pairLaw (f : Survivor → Survivor → ℝ) :
    t.law.E (fun i => pair (t.L i) f) =
      factor*((Draw.uniform Survivor).E (fun x => (Draw.uniform Survivor).E (f x))) +
      (1-factor)*((Draw.uniform Survivor).E fun x => f x x) := by
  simp only [Draw.E,law,pair,div_mul_div_comm,← sum_div,t.expanded,Draw.uniform,
    ← Finset.mul_sum,survivor_card,Nat.cast_ofNat,factor]
  ring

end Tickets

/-- A bijective relabeling preserves the uniform product expectation (sec:reuse). -/
lemma uniform_pair {A F : Type} [Fintype A] [Fintype F] [Nonempty A] [Nonempty F]
    (e : A ≃ F) (f : F → F → ℝ) :
    (Draw.uniform A).E (fun x => (Draw.uniform A).E (fun y => f (e x) (e y))) =
    (Draw.uniform F).E (fun x => (Draw.uniform F).E (f x)) := by
  have k (x) := uniform_equiv e (f x)
  simp_rw [k]
  exact uniform_equiv e (fun x => (Draw.uniform F).E (f x))

/-- The first entry of an ordered pair has the uniform slot marginal (sec:reuse). -/
lemma left {A : Type} (v : Slot → A) (f : A → ℝ) :
    pair v (fun x _ => f x) = (Draw.uniform Slot).E (fun i => f (v i)) := by
  rw [pair,observe_left]
  simp only [Draw.E,Draw.uniform,Fintype.card_fin,← Finset.mul_sum,Nat.cast_ofNat]
  ring

#print axioms Tickets.pairLaw
#print axioms uniform_pair
#print axioms left
end MIPStar.GapFormal.ScalePrice.Prism
