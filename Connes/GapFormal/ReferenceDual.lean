import Connes.GapFormal.WiringData

/-! costcircuit.tex. Track a dual vector by its evaluation at every fixed input. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Reference
open Finset Circuit First Feed
open First.Slot (Control Mode Side Prompt Geo Private Shared Pad)
open Wide (V Answer)
open First.Stage (Triple Packet Step Node)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
open Module (Dual)
open Wiring (Kind kind)

variable {A B C : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] {l k : X → Dual F A}

/-- Access to every fixed evaluation of a varying functional (sec:packing). -/
def Knows (a : Bank F X) (l : X → Dual F A) :=
  ∀ v, Seen a (fun x => l x v)

namespace Knows

/-- Enlarging a bank preserves evaluation on fixed vectors (sec:packing). -/
lemma mono (h : Knows a l) (p : a ≤ b) : Knows b l := fun v => (h v).mono p

/-- Pointwise equality transfers all known evaluations (sec:packing). -/
lemma congr (h : Knows a l) (p : ∀ x v, l x v = k x v) : Knows a k :=
  fun v => (h v).congr (fun x => p x v)

/-- Precomposition with a fixed linear map preserves known evaluations (sec:packing). -/
lemma comp (h : Knows a l) (t : B →ₗ[F] A) : Knows a (fun x => (l x).comp t) :=
  fun v => h (t v)

/-- Add the evaluations of two functionals (sec:packing). -/
lemma add (h : Knows a l) (g : Knows a k) : Knows a (fun x => l x + k x) :=
  fun v => (h v).add (g v)

/-- Subtract the evaluations of two functionals (sec:packing). -/
lemma sub (h : Knows a l) (g : Knows a k) : Knows a (fun x => l x - k x) :=
  fun v => (h v).sub (g v)

variable {d : X → Dual F (A × B)}

/-- Read the restriction to the left summand (sec:packing). -/
lemma fst (h : Knows a d) : Knows a (fun x => (d x).comp (LinearMap.inl F A B)) :=
  h.comp _

/-- Read the restriction to the right summand (sec:packing). -/
lemma snd (h : Knows a d) : Knows a (fun x => (d x).comp (LinearMap.inr F A B)) :=
  h.comp _

/-- Combine the two restrictions to evaluate on every pair (sec:packing). -/
lemma pair (h : Knows a (fun x => (d x).comp (LinearMap.inl F A B)))
    (g : Knows a (fun x => (d x).comp (LinearMap.inr F A B))) : Knows a d := by
  rintro ⟨u,v⟩
  refine ((h u).add (g v)).congr fun x => ?_
  simp only [LinearMap.comp_apply,LinearMap.inl_apply,LinearMap.inr_apply,← map_add,
    Prod.mk_add_mk,add_zero,zero_add]

end Knows
#print axioms Knows.pair
#print axioms Knows.comp
end MIPStar.GapFormal.ScalePrice.Reference
