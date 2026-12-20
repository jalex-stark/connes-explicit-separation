import Connes.GapFormal.WiringRanks

/-! costcircuit.tex. The two mode classes, two type bits and three rank flags. -/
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
variable (d : Control F) {s : X → Slot.Seed F} (i : Side)

/-- Pilot classes and two shared type bits (sec:packing). -/
abbrev Panel := (Kind × Kind) × Bool × Bool
/-- Complete finite control data including the rank flags (sec:packing). -/
abbrev Stamp := Panel × Ranks

/-- Read the specified player's pilot choice (sec:packing). -/
def mode (s : Slot.Seed F) := Slot.play d (Slot.take i s).1
/-- Type bit from the common line flag (sec:packing). -/
def tag (s : Slot.Seed F) := Slot.bit d s.1.1.1
/-- Type bit from the common full or prefix flag (sec:packing). -/
def axis (s : Slot.Seed F) := Slot.bit d s.1.1.2
/-- Collect the two pilot classes, both type bits and all three rank flags (sec:packing). -/
def stamp (s : Slot.Seed F) : Stamp :=
  (((kind (mode d false s),kind (mode d true s)),tag d s,axis d s),
    ranks (Slot.raw s.2.1) (Slot.raw s.2.2))

/-- Read the local mode class of a specified player (sec:packing). -/
def own (z : Stamp) := if i then z.1.1.2 else z.1.1.1
/-- Determine whether to retain the comparison under the rank rules (sec:packing). -/
def live (z : Stamp) : Bool :=
  match z.1.1.1,z.1.1.2 with
  | .line,.line => z.2.1
  | .line,.full => z.2.2.1
  | .full,.line => z.2.2.2
  | _,_ => true

/-- Require the control lookups used to select the physical comparison (sec:packing). -/
def Active (a : Bank F X) (d : Control F) (s : X → Slot.Seed F) :=
  (∀ j, Lookup a (fun x => mode d j (s x))) ∧ Lookup a (fun x => stamp d (s x))

omit [Fintype F] [CharP F 2] in
/-- The control data recover the player's mode class (sec:packing). -/
lemma owns (s : Slot.Seed F) : own i (stamp d s) = kind (mode d i s) := by
  cases i <;> rfl

omit [Fintype F] [CharP F 2] in
/-- The retention bit agrees exactly with the slot's rank condition (sec:packing). -/
lemma live_iff (s : Slot.Seed F) : live (stamp d s) = true ↔ Slot.keep d s := by
  simp only [live,stamp,mode,Slot.take,Bool.false_eq_true,if_false,if_true,Slot.keep]
  cases Slot.play d s.2.1.1 <;> cases Slot.play d s.2.2.1 <;>
    simp [kind,Slot.includePair,ranks]

#print axioms owns
#print axioms live_iff
end MIPStar.GapFormal.ScalePrice.Wiring
