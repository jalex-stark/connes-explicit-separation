import Connes.GapFormal.WiringMinors

/-! costcircuit.tex. Cost of testing both directions and their joint rank. -/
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
variable {u v : X → V F}

omit [Fintype F] [CharP F 2] in
/-- Read the first four coordinates by a linear projection (sec:packing). -/
lemma head (h : View a u) : View a (fun x => Slot.head (u x)) :=
  View.array fun i => h.atIndex (Slot.four i)

include r in
/-- Compute all six determinants using twelve field products (sec:packing). -/
lemma determinants (h : View a u) (k : View a v) :
    Can a (12*4) (fun b => View b (fun x => minors (u x) (v x))) := by
  let z (i : Fin 6) x := minors (u x) (v x) i
  have l (i : Fin 6) : Can a (2*4) (fun b => Seen b (z i)) := by
    let p := (order i).val
    have f := ((head h).atIndex p.1).seen.mul r ((head k).atIndex p.2).seen
    have g := ((head h).atIndex p.2).seen.mul r ((head k).atIndex p.1).seen
    exact (f.pair g).map fun _ _ t => t.1.sub t.2
  exact (Can.each (R:=fun i b => Seen b (z i)) l).map fun _ _ t => View.fields t

variable (q : Fintype.card F = 2^18)
include r q

/-- Test one projected direction for nonzero (sec:packing). -/
lemma regular (h : View a u) :
    Can a (4*(34*4)+3) (fun b => Lookup b (fun x => decide (Slot.regular (u x)))) :=
  (test r (n:=3) q (head h)).map fun _ _ l => l.congr fun x => by simp [Slot.regular]

/-- Compute the joint rank test by detecting a nonzero determinant (sec:packing). -/
lemma rank_seen (h : View a u) (k : View a v) :
    Can a (12*4+6*(34*4)+5)
      (fun b => Lookup b (fun x => decide (Slot.independent (u x) (v x)))) := by
  refine (determinants r h k).seq (n:=6*(34*4)+5) fun b _ t => ?_
  exact (test r (n:=5) q t).map fun _ _ l => l.congr fun x => by simp [rank]

#print axioms regular
#print axioms rank_seen
end MIPStar.GapFormal.ScalePrice.Wiring
