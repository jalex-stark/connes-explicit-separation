import Connes.GapFormal.WiringDispatch

/-! costcircuit.tex. The comparison chosen by each pair of modes. -/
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
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) (d : Control F) (i : Side)
    {s : X → Slot.Seed F} {y : X → Answer F}

open Wide (readAt)
open Slot (singleton)
/-- Candidate comparison triples from one slot reply (sec:packing). -/
def options (z : Geo F) (p : F) (m n : Mode) (y : Answer F) : Branch → Triple F
  | .point => singleton (readAt p y)
  | .payload t => singleton (payload r e c t z.1 z.2.1 z.2.2.1 (readAt p y))
  | .last => singleton (Arc.last (Slot.chain y))
  | .first => singleton (Arc.init (Slot.chain y))
  | .triple => Stage.triple (stage n) (Slot.chain y)
  | .reply => Stage.supply r.sym (z.2.2.1 (stage m)) z.2.2.2 (Slot.report y)

/-- The routing table gives the correct summary for each pilot pair (sec:packing). -/
lemma routes (t o : Bool) (z : Geo F) (p : F) (m n : Mode) (y : Answer F) :
    lookup (options r e c z p m n y) (route i t o (kind m) (kind n)) =
      Slot.summary r e c i t o z p m n y := by
  cases m <;> cases n <;> try rfl
  · by_cases h : t = Slot.facing (!i) o <;> simp [route,kind,Slot.summary,h,lookup,options]
  · by_cases h : t = Slot.facing i o <;> simp [route,kind,Slot.summary,h,lookup,options]

/-- Suppress all branches when the rank condition fails (sec:packing). -/
def selectBranch (z : Stamp) :=
  if live z then route i z.1.2.1 z.1.2.2 (own i z) (own (!i) z) else none

/-- Compute the list of candidates at the actual seed and reply (sec:packing). -/
def candidates (s : Slot.Seed F) (y : Answer F) :=
  options r e c s.1.2 (Slot.take i s).2.2.1 (mode d i s) (mode d (!i) s) y

/-- Evaluate the specified side of the physical comparison (sec:packing). -/
def actual (s : Slot.Seed F) (y : Answer F) :=
  let z := Slot.actual r e c d s
  if i then z.2 y else z.1 y

#print axioms routes
end MIPStar.GapFormal.ScalePrice.Wiring
