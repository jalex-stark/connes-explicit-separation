import Connes.GapFormal.CircuitPins

/-! costcircuit.tex. Sequential composition preserves forced values. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

variable {a b c : Bank F X} {f g : X → F}

namespace Pins

/-- Compose forced extensions when the later one uses the earlier values (sec:packing). -/
lemma seq (h : Pins a b) (k : Pins (a.join b) c) : Pins a (b.join c) := by
  obtain ⟨r,u⟩ := h
  obtain ⟨s,v⟩ := k
  let p : a.I ⊕ b.I → a.I ⊕ b.I ⊕ c.I := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let q : (a.I ⊕ b.I) ⊕ c.I → a.I ⊕ b.I ⊕ c.I := Sum.elim p (Sum.inr ∘ Sum.inr)
  refine ⟨(r.move p).both (s.move q),fun x z hz => ?_⟩
  rw [Rules.both_iff]
  change r.Holds (z ∘ p) ∧ s.Holds (z ∘ q) ↔ z ∘ Sum.inr = Sum.elim (b.val x) (c.val x)
  rw [u x _ hz,joined_iff]
  exact and_congr_right fun l => v x _ ((joined_iff ..).mpr ⟨hz,l⟩)

/-- Extra intact cells are harmless (sec:packing). -/
lemma larger (h : Pins a c) (k : a ≤ b) : Pins b c := by
  obtain ⟨r,u⟩ := h
  obtain ⟨p,hp⟩ := k
  refine ⟨r.move (Sum.map p id),fun x z hz => u x _ ?_⟩
  change (z ∘ Sum.inl) ∘ p = _
  rw [hz,hp]

/-- Combine two independently forced extensions of a common bank (sec:packing). -/
lemma parallel (h : Pins a b) (k : Pins a c) : Pins a (b.join c) :=
  h.seq (k.larger (Bank.left ..))

end Pins
#print axioms Pins.seq
#print axioms Pins.parallel
end MIPStar.GapFormal.ScalePrice.Circuit
