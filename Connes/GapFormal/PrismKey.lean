import Connes.GapFormal.PrismPair

/-! Dinur/paper/costreuse.tex. Transfer the ticket draw into the
actual 29-bit field of the batch prompt, with zero mass on unused tags. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Prism
open Wire Signal Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 512
set_option synthInstance.maxSize 4096
open scoped Classical

/-- A rational draw on 29-bit tags and twelve field entries realizing the pair law (sec:reuse). -/
structure Design (F : Type) [Fintype F] [Nonempty F] where
  p : Draw Tag
  rational : FiniteOdds p
  R : Tag → Slot → F
  joint : ∀ f : F → F → ℝ, p.E (fun t => pair (R t) f) =
    factor*((Draw.uniform F).E (fun x => (Draw.uniform F).E (f x))) +
      (1-factor)*((Draw.uniform F).E fun x => f x x)

variable {F : Type} [Fintype F] [Nonempty F]

/-- Assign the weighted families to actual tags and give unused tags zero probability
(sec:reuse). -/
theorem design (q : Fintype.card F = 2^18) : Nonempty (Design F) := by
  obtain ⟨t⟩ := exists_tickets
  obtain ⟨k⟩ := Function.Embedding.nonempty_of_card_le t.fits
  let e : Survivor ≃ F := Fintype.equivOfCardEq (by rw [survivor_card,q];decide)
  let w := fun i j => e (t.L i j)
  let R := Function.extend k w (Classical.arbitrary (Tag → Slot → F))
  refine ⟨⟨t.law.map k,t.odds.map _,R,fun f => ?_⟩⟩
  have u (i) : R (k i) = w i := k.injective.extend_apply _ _ i
  simp only [Draw.map_E,u]
  have m := t.pairLaw (fun x y => f (e x) (e y))
  rw [uniform_pair e f,uniform_equiv e (fun x => f x x)] at m
  exact m

namespace Design
variable (d : Design F)

/-- A uniformly selected slot under the tag law gives a uniform field element (sec:reuse). -/
theorem single (f : F → ℝ) :
    d.p.E (fun t => (Draw.uniform Slot).E fun i => f (d.R t i)) = (Draw.uniform F).E f := by
  have m := d.joint (fun x _ => f x)
  simp only [left,Draw.const] at m
  rw [m]; ring

/-- The distinct-slot expectation dominates the indicated fraction of the independent law
(sec:reuse). -/
theorem dominate {f : F → F → ℝ} (h : ∀ x y, 0 ≤ f x y) :
    factor*((Draw.uniform F).E (fun x => (Draw.uniform F).E (f x))) ≤
      d.p.E (fun t => pair (d.R t) f) := by
  rw [d.joint]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num [factor]) (Draw.nn _ fun x => h x x))

end Design
#print axioms design
#print axioms Design.single
#print axioms Design.dominate
end MIPStar.GapFormal.ScalePrice.Prism
