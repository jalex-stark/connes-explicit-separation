import Connes.GapFormal.WiringSelect

/-! costcircuit.tex. Prefix checksum, selected evaluation and independent hash. -/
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
variable {m n : X → Mode} {z : X → V F} {k : X → Stage.Report F} {y : X → Answer F}

variable [Algebra (ZMod 2) F]
open Wire (evalAt)
open Stage (Report checksum supply)

omit [Fintype F] in
/-- Compute the checksum using four fixed evaluations (sec:packing). -/
lemma checksum_seen (h : View a y) :
    Seen a (fun x => checksum r.sym (fun t => evalAt (n:=68) t (Slot.report (y x)))) :=
  Seen.sum (u:=fun i x => evalAt (n:=68) (r.sym i) (Slot.report (y x)))
    (fun i => fixed (r.sym i) (prev h))

omit [Algebra (ZMod 2) F] in
include r in
/-- Form the independent linear hash of the 69 coefficients (sec:packing). -/
lemma hash (l : View a y) (h : View a k) :
    Can a (69*4) (fun b => Seen b (fun x => Power.linear (k x) (Slot.report (y x)))) := by
  have g := Seen.products r (u:=fun i x => k x i) (v:=fun i x => Slot.report (y x) i)
    (fun i => (h.atIndex i).seen) (fun i => ((prev l).atIndex i).seen)
  exact g.map fun _ _ p => Seen.sum (u:=fun i x => k x i * Slot.report (y x) i) p

/-- Build the prefix triple using at most 290 field products (sec:packing). -/
lemma supply_seen (l : View a y) (h : View a k) (t : Lookup a m) (u : View a z) :
    Can a (290*4) (fun b =>
      View b (fun x => supply r.sym (z x (stage (m x))) (k x) (Slot.report (y x)))) := by
  have g := (select r (t.map stage) u).seq (n:=68*4) fun _ p q =>
    horner r q ((prev l).mono p)
  exact (g.pair (hash r l h)).map fun _ p q =>
    (((checksum_seen r l).mono p).view.pair q.1.view).pair q.2.view

#print axioms supply_seen
end MIPStar.GapFormal.ScalePrice.Wiring
