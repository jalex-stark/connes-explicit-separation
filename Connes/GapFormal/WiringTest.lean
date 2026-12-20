import Connes.GapFormal.WiringBoolean

/-! costcircuit.tex. Testing a vector for nonzero with n−1 gate OR. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wiring
open Finset Circuit First Feed
open First.Slot (Control Mode Side Prompt Geo Private Shared Pad)
open Wide (V Answer)
open First.Stage (Triple Packet Step Node)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}

variable [Fintype F] [CharP F 2] (r : Root F)

include r in
/-- Assemble a vector nonzero test from scalar nonzero tests and binary gates (sec:packing). -/
lemma test {n : ℕ} {u : X → Fin (n+1) → F}
    (q : Fintype.card F = 2^18) (h : View a u) :
    Can a ((n+1)*(34*4)+n) (fun b => Lookup b (fun x => decide (u x ≠ 0))) := by
  let R (i : Fin (n+1)) (b : Bank F X) := Lookup b (fun x => decide (u x i ≠ 0))
  have v := Can.each (R:=R) fun i => nonzero r q (h.atIndex i).seen
  rw [Fintype.card_fin] at v
  refine v.seq fun b _ k => ?_
  let z (i : Fin (n+1)) (x : X) : F := if u x i = 0 then 1 else 0
  have l (i) : Seen b (z i) := by
    refine (k i (fun x => if x then 0 else 1)).congr fun x => ?_
    by_cases w : u x i = 0 <;> simp [z,w]
  have t := binary_product r l (by intro i x; unfold z; split <;> simp)
  exact t.map fun _ _ j => detect j

/-- Pairs of distinct projected coordinates in increasing order (sec:packing). -/
abbrev IndexPair := {p : Fin 4 × Fin 4 // p.1 < p.2}

/-- Enumerate the six ordered pairs of the four projected coordinates (sec:packing). -/
def order : Fin 6 ≃ IndexPair :=
  Fintype.equivOfCardEq (by decide)

/-- Compute the determinant for each pair of coordinates (sec:packing). -/
def minors (u v : V F) (i : Fin 6) :=
  let p := (order i).val
  Slot.head u p.1 * Slot.head v p.2 - Slot.head u p.2 * Slot.head v p.1

#print axioms test
#print axioms minors
end MIPStar.GapFormal.ScalePrice.Wiring
