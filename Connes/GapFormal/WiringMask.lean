import Connes.GapFormal.WiringChoose

/-! costcircuit.tex. Which of the whole fields are observed at each pilot? -/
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


/-- Pilot classes with the particular prefix stage suppressed (sec:packing). -/
inductive Kind where
  | line
  | full
  | prior
  | skip
  deriving DecidableEq, Fintype

/-- Map each pilot to its class (sec:packing). -/
def kind : Mode → Kind
  | .line => .line
  | .full => .full
  | .prior _ => .prior
  | .skip => .skip

/-- There are four classes (sec:packing). -/
lemma kinds : Fintype.card Kind = 4 := by decide

/-- Test whether a particular address is shared at this pilot (sec:packing). -/
def address (b : Bool) (k : Kind × Bool) : Prop :=
  k.1 = .full ∨ k.1 = .prior ∨ (k.1 = .line ∧ b = k.2)

/-- Determine whether to expose the shared weight vector (sec:packing). -/
def sharedWeight (m : Mode) := kind m = .full ∨ kind m = .prior

/-- Determine whether a challenge coordinate is visible (sec:packing). -/
def shown (i : Step) : Mode → Prop
  | .line | .full => True
  | .prior j => i < j
  | .skip => False

/-- Merge shared fields with private filler according to the pilot and type (sec:packing). -/
def merge (m : Mode) (t : Bool) (s v : Geo F) : Geo F :=
  ((if address false (kind m,t) then s.1.1 else v.1.1,
    if address true (kind m,t) then s.1.2 else v.1.2),
    if sharedWeight m then s.2.1 else v.2.1,
    (fun i => if shown i m then s.2.2.1 i else v.2.2.1 i),
    if m = .full then s.2.2.2 else v.2.2.2)

/-- Apply the private translation only to the line origin (sec:packing). -/
def shifted (m : Mode) (s : Geo F) (x : F) (u : V F) : Geo F :=
  (s.1,s.2.1,if kind m = .line then s.2.2.1 - x • u else s.2.2.1,s.2.2.2)

#print axioms merge
#print axioms kinds
end MIPStar.GapFormal.ScalePrice.Wiring
