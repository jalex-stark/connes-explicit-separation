import Connes.GapFormal.ReferenceBasis

/-! costcircuit.tex. Controlled blocks in the transpose of the character map. -/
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
variable [Fintype F] [CharP F 2] (r : Root F)

/-- The bank evaluates the functional after a variable linear map (sec:packing). -/
def Applied (a : Bank F X) (l : X → Dual F A) (p : X → A →ₗ[F] A) :=
  Knows a (fun x => (l x).comp (p x))

namespace Applied

omit [CharP F 2] [Fintype F] in
/-- Combine the actions on the two blocks of a product (sec:packing). -/
lemma prod {f : X → Dual F (A × B)} {p : X → A →ₗ[F] A} {q : X → B →ₗ[F] B}
    (h : Applied a (fun x => (f x).comp (LinearMap.inl F A B)) p)
    (k : Applied a (fun x => (f x).comp (LinearMap.inr F A B)) q) :
    Applied a f (fun x => (p x).prodMap (q x)) := by
  rintro ⟨z,w⟩
  refine ((h z).add (k w)).congr fun x => ?_
  simp only [LinearMap.comp_apply,LinearMap.prodMap_apply,LinearMap.inl_apply,
    LinearMap.inr_apply,← map_add,Prod.mk_add_mk,add_zero,zero_add]

end Applied

/-- Keep or zero a whole block according to the control (sec:packing). -/
def enable (F A : Type) [Field F] [AddCommGroup A] [Module F A] (p : Prop) : A →ₗ[F] A :=
  if p then LinearMap.id else 0

include r in
/-- Apply a controlled identity using one product per coordinate (sec:packing). -/
lemma enabled [Fintype A] {n : ℕ} (w : Width F A n) (h : Knows a l)
    {j : X → I} (v : Lookup a j) (p : I → Prop) :
    Can a (n*4) (fun b => Applied b l (fun x => enable F A (p (j x)))) := by
  refine (switch r w h v p).map fun _ _ t => Knows.congr t ?_
  intro x z
  by_cases u : p (j x) <;> simp [enable,u]

#print axioms Applied.prod
#print axioms enabled
end MIPStar.GapFormal.ScalePrice.Reference
