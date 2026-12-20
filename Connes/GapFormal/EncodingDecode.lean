import Connes.GapFormal.EncodingSummary

/-! costpacked.tex. Allocate cells and recover a preimage on legal records. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Encoding
open Finset Circuit Feed
open First hiding Record
open First.Slot (Control Side Prompt)
open Tableau (Role AKey BKey)
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}

open Lists (Row Rows Cell cells)
open Second (Point)
open SumTest (Record Cubic)
variable (l : Input F X cells) (m : Input F Y cells)

/-- Allocate distinct cells to the bank coordinates (sec:packed). -/
def loc : l.bank.I ↪ Cell := place l.count

/-- Write the bank entries to their allocated cells and zero the rest (sec:packed). -/
def pack (x : X) : Record F := pad (loc l) (l.bank.val x)

/-- Extract the bank entries from an arbitrary record (sec:packed). -/
def crop (v : Record F) := v ∘ loc l

/-- Reading an encoded record recovers every bank entry (sec:packed). -/
lemma cropped (x : X) : crop l (pack l x) = l.bank.val x :=
  funext fun i => padded _ _ i

/-- Choose the three sets of local legality checks supplied by the input (sec:packed). -/
def laws : Rules F l.bank.I l.bank.I := l.legal.choose

/-- Legal bank entries are exactly those obtained from some input (sec:packed). -/
lemma legal (v : Record F) :
    (laws l).Holds (crop l v) ↔ ∃ x, crop l v = l.bank.val x :=
  l.legal.choose_spec _

/-- An encoded record passes the local checks (sec:packed). -/
lemma honest (x : X) : (laws l).Holds (crop l (pack l x)) :=
  (legal l _).mpr ⟨x,cropped l x⟩

variable [Nonempty X]

/-- Inactive fields of a raw answer need not be unique. Recover any legal preimage (sec:packed). -/
def decode (v : Record F) : X :=
  if h : (laws l).Holds (crop l v) then ((legal l v).mp h).choose else Classical.arbitrary X

/-- On legal records the chosen decoder recovers all bank entries (sec:packed). -/
lemma decoded (v : Record F) (h : (laws l).Holds (crop l v)) :
    crop l v = l.bank.val (decode l v) := by
  rw [decode,dif_pos h]
  exact ((legal l v).mp h).choose_spec

#print axioms cropped
#print axioms honest
#print axioms decoded
end MIPStar.GapFormal.ScalePrice.Encoding
