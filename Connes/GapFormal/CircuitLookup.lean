import Connes.GapFormal.CircuitPatterns

/-! costcircuit.tex. All control functions of a known tuple of bits. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]


/-- Free access to any field-valued table indexed by this signal (sec:packing). -/
def Lookup (a : Bank F X) (u : X → I) := ∀ p : I → F, Seen a (fun x => p (u x))

namespace Lookup
variable {a b c : Bank F X} {f g : X → F}
variable {u : X → I} {v : X → J}

/-- Preserve lookup access after enlarging the bank (sec:packing). -/
lemma mono (h : Lookup a u) (k : a ≤ b) : Lookup b u :=
  fun p => (h p).mono k

/-- Postprocess an available lookup by any fixed function (sec:packing). -/
lemma map (h : Lookup a u) (p : I → J) : Lookup a (fun x => p (u x)) :=
  fun g => h (g ∘ p)

/-- Transfer lookup access by pointwise equality (sec:packing). -/
lemma congr (h : Lookup a u) {w : X → I} (k : ∀ x, u x = w x) : Lookup a w :=
  funext k ▸ h

/-- Constant lookup values need no additional cells (sec:packing). -/
lemma const (i : I) : Lookup a (fun _ => i) := fun _ => Seen.const _

/-- Construct a lookup from the individual equality indicators (sec:packing). -/
lemma indicators [Fintype I] [DecidableEq I]
    (h : ∀ i, Seen a (fun x => if i = u x then 1 else 0)) : Lookup a u := by
  intro p
  refine (Seen.sum (u:=fun i x => p i * (if i = u x then 1 else 0))
    (fun i => (h i).scale (p i))).congr ?_
  intro x
  simp

/-- Use one binary indicator to provide arbitrary Boolean lookups (sec:packing). -/
lemma bool {w : X → Bool} (h : Seen a (fun x => if w x then 1 else 0)) : Lookup a w := by
  intro p
  refine ((Seen.const (p false)).add (h.scale (p true - p false))).congr ?_
  intro x
  cases w x <;> simp

end Lookup
#print axioms Lookup.indicators
end MIPStar.GapFormal.ScalePrice.Circuit
