import Connes.GapFormal.CircuitBank

/-! costcircuit.tex. Affine operations on computed expressions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]


/-- A scalar readable by a cubic formula on the correct record (sec:packing). -/
def Seen (a : Bank F X) (f : X → F) := ∃ r : (a.I → F) → F, Formula r ∧ ∀ x, r (a.val x) = f x

namespace Seen
variable {a b c : Bank F X} {f g : X → F}

/-- Read a stored cell as a cubic expression (sec:packing). -/
lemma read (a : Bank F X) (i : a.I) : Seen a (fun x => a.val x i) :=
  ⟨_,Formula.entry i,fun _ => rfl⟩

/-- Read an allowed power of a stored cell (sec:packing). -/
lemma power (a : Bank F X) (i : a.I) (k : Fin 4) :
    Seen a (fun x => a.val x i ^ k.val) :=
  ⟨_,Formula.power i k,fun _ => rfl⟩

/-- Represent a constant without adding cells (sec:packing). -/
lemma const (r : F) : Seen a (fun _ => r) := ⟨_,Formula.const r,fun _ => rfl⟩

/-- Transfer a computed expression along pointwise equality (sec:packing). -/
lemma congr (h : Seen a f) (k : ∀ x, f x = g x) : Seen a g := funext k ▸ h

/-- Reuse a computed expression after enlarging the bank (sec:packing). -/
lemma mono (h : Seen a f) (k : a ≤ b) : Seen b f := by
  obtain ⟨p,hp⟩ := k
  obtain ⟨r,hr,e⟩ := h
  exact ⟨_,hr.reindex p,fun x => by rw [hp,e]⟩

/-- Add computed field expressions (sec:packing). -/
lemma add (h : Seen a f) (k : Seen a g) : Seen a (fun x => f x + g x) := by
  obtain ⟨r,hr,e⟩ := h
  obtain ⟨t,ht,d⟩ := k
  exact ⟨_,hr.add ht,fun x => by rw [e,d]⟩

/-- Subtract computed field expressions (sec:packing). -/
lemma sub (h : Seen a f) (k : Seen a g) : Seen a (fun x => f x - g x) := by
  obtain ⟨r,hr,e⟩ := h
  obtain ⟨t,ht,d⟩ := k
  exact ⟨_,hr.sub ht,fun x => by rw [e,d]⟩

/-- Multiply a computed field expression by a constant (sec:packing). -/
lemma scale (r : F) (h : Seen a f) : Seen a (fun x => r * f x) := by
  obtain ⟨u,h,e⟩ := h
  exact ⟨_,h.scale _,fun x => by rw [e]⟩

/-- Compute a finite sum of available expressions (sec:packing). -/
lemma sum [Fintype I] {u : I → X → F} (h : ∀ i, Seen a (u i)) :
    Seen a (fun x => ∑ i, u i x) := by
  choose r hr e using h
  exact ⟨_,Formula.sum hr,fun x => by simp only [e]⟩

end Seen
#print axioms Seen.mono
#print axioms Seen.add
#print axioms Seen.sum
end MIPStar.GapFormal.ScalePrice.Circuit
