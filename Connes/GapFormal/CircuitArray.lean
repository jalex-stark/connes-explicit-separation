import Connes.GapFormal.CircuitView

/-! costcircuit.tex. Affine access to indexed data. -/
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
variable {A B C : Type} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] [AddCommGroup C] [Module F C]
    {u v : X → A} {w : X → B}

namespace View
/-- Read one entry of an available vector array (sec:packing). -/
lemma atIndex {z : X → I → A} (h : View a z) (i : I) : View a (fun x => z x i) :=
  h.linear (LinearMap.proj i)

/-- Form the sum of available vectors (sec:packing). -/
lemma sum [Fintype I] {z : I → X → A} (h : ∀ i, View a (z i)) :
    View a (fun x => ∑ i, z i x) := by
  intro l
  simp only [map_sum]
  exact Seen.sum (u:=fun i x => l (z i x)) fun i => h i l

/-- Assemble indexed vectors when every component is available (sec:packing). -/
lemma array [Fintype I] {z : X → I → A} (h : ∀ i, View a (fun x => z x i)) :
    View a z := by
  let p i := LinearMap.single F (fun _ : I => A) i
  refine (sum (z:=fun i x => p i (z x i)) (fun i => (h i).linear (p i))).congr fun x => ?_
  exact LinearMap.sum_single_apply (fun _ : I => A) (z x)

/-- Assemble a field vector from scalar expressions (sec:packing). -/
lemma fields [Fintype I] {z : X → I → F} (h : ∀ i, Seen a (fun x => z x i)) :
    View a z := array fun i => (h i).view

/-- A bank exposes its entire stored vector (sec:packing). -/
lemma bank (a : Bank F X) : View a a.val := fields (Seen.read a)

end View
#print axioms View.array
#print axioms View.bank
end MIPStar.GapFormal.ScalePrice.Circuit
