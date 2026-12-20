import Connes.GapFormal.WiringQuadratic

/-! costcircuit.tex. Paying for the grouped quadratic in two layers. -/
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


open Power (Tail tail)
variable [Fintype F] [CharP F 2] (r : Root F)

variable {d : X → Tail Axis F} {z : X → Axis → F}

omit [Fintype F] [CharP F 2] in
/-- Compute an inner linear sum from the available monomial factors (sec:packing). -/
lemma inside_seen (l : ∀ i, Seen a (fun x => (d x).1 i))
    (k : ∀ j, Seen a (fun x => (d x).2 j * z x (right j))) (i : Axis) :
    Seen a (fun x => inside (d x) (z x) i) := by
  refine (l i).add (Seen.sum (u:=fun j x =>
    if left j = i then (d x).2 j * z x (right j) else 0) ?_)
  intro j
  by_cases h : left j = i
  · simpa only [if_pos h] using k j
  simp only [if_neg h]
  exact Seen.const _

include r in
/-- Evaluate the grouped quadratic tail using 170 field products (sec:packing). -/
lemma eval_tail (l : ∀ i, Seen a (fun x => (d x).1 i))
    (k : ∀ j, Seen a (fun x => (d x).2 j)) (v : ∀ i, Seen a (fun x => z x i)) :
    Can a (170*4) (fun b => Seen b (fun x => tail (d x) (z x))) := by
  have h := Seen.products r (u:=fun j x => (d x).2 j) (v:=fun j x => z x (right j))
    k (fun j => v _)
  rw [pairs] at h
  refine h.seq (n:=17*4) ?_
  intro b hb u
  have q := Seen.products r (u:=fun i x => inside (d x) (z x) i) (v:=fun i x => z x i)
    (inside_seen (fun i => (l i).mono hb) u) (fun i => (v i).mono hb)
  rw [axes] at q
  refine q.map fun c _ j => ?_
  simp only [regroup]
  exact Seen.sum (u:=fun i x => inside (d x) (z x) i * z x i) j

#print axioms eval_tail
end MIPStar.GapFormal.ScalePrice.Wiring
