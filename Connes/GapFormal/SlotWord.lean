import Connes.GapFormal.SlotPilot

/-! costfirst.tex. The local view including every private filler and both type words. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Slot
open Signal (Draw)
open Arc Stage Finset
open Wide (V Answer Lines through readAt Outcome)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A B Z : Type} [Field F] [Fintype F]
local notation "U" => Draw.uniform


/-- Pair of old addresses, weights and transcript packet (sec:intermediate). -/
abbrev Geo (F : Type) := First.Pair F × First.Weight F × Packet F
/-- Unused field coordinates padding the local prompt (sec:intermediate). -/
abbrev Pad (F : Type) := Fin 24 → F
/-- Common flag entries and data of the two questions (sec:intermediate). -/
abbrev Shared (F : Type) := (F × F) × Geo F
/-- Local random fields for selecting a mode, line and filler (sec:intermediate). -/
abbrev Private (F : Type) := F × (V F × F) × F × Geo F × Pad F
/-- Visible question after selecting the local fields (sec:intermediate). -/
abbrev Prompt (F : Type) := F × (V F × F) × Geo F × Pad F
/-- All common and private randomness for one slot (sec:intermediate). -/
abbrev Seed (F : Type) := Shared F × Private F × Private F
/-- Index of the receiving player (sec:intermediate). -/
abbrev Side := Bool

/-- Raw direction stored in the private data (sec:intermediate). -/
def raw (v : Private F) := v.2.1.1
/-- Private replacement for hidden data (sec:intermediate). -/
def fill (v : Private F) := v.2.2.2.1
/-- Private padding of the local word (sec:intermediate). -/
def tail (v : Private F) := v.2.2.2.2
/-- Line direction and parameter used by the receiving player (sec:intermediate). -/
def bearing (v : Private F) : Bearing F := (raw v,v.2.2.1)
/-- Select one player's private seed (sec:intermediate). -/
def take (i : Side) (s : Seed F) := if i then s.2.2 else s.2.1

/-- Resolve the transcript role from the player index and flag (sec:intermediate). -/
def facing (i t : Bool) := if i then !t else t
/-- Replace the address of a designated role (sec:intermediate). -/
def insert (d : Bool) (x : Addr F) (p : First.Pair F) : First.Pair F :=
  if d then (p.1,x) else (x,p.2)

/-- Overwrite a filler vector with the revealed prefix (sec:intermediate). -/
def extendPast (j : Step) (x : Past F j) (z : V F) : V F :=
  fun i => if h : i.val < j.val then x ⟨i.val,h⟩ else z i

/-- Fill all unexposed prefix data using private entries (sec:intermediate). -/
def masked (j : Step) (p : First.Pair F) (w : First.Weight F) (x : Past F j) (b : Geo F) :
    Geo F := (p,w,extendPast j x b.2.2.1,b.2.2.2)
/-- Place a single address and line origin in a privately filled word (sec:intermediate). -/
def single (t : Bool) (a : Addr F) (z : V F) (b : Geo F) : Geo F :=
  (insert t a b.1,b.2.1,z,b.2.2.2)

variable (d : Control F) (i : Side)

/-- Choose the flag entry appropriate to the selected mode (sec:intermediate). -/
def flag (s : Shared F) (v : Private F) : F :=
  match play d v.1 with
  | .line => s.1.1
  | .full | .prior _ => s.1.2
  | .skip => v.2.1.2

/-- Select and mask the shared data according to the local pilot (sec:intermediate). -/
def cover (s : Shared F) (v : Private F) : Geo F :=
  match play d v.1 with
  | .line =>
    let t := bit d s.1.1
    single t (key t s.2.1) (through s.2.2.2.1 (bearing v)).1 (fill v)
  | .full => s.2
  | .prior j => masked j s.2.1 s.2.2.1 (past j s.2.2.2.1) (fill v)
  | .skip => fill v

/-- Assemble a visible prompt from shared and private data (sec:intermediate). -/
def showTo (s : Shared F) (v : Private F) : Prompt F :=
  (v.1,(raw v,flag d s v),cover d s v,tail v)

/-- Question given to a player at a specified seed (sec:intermediate). -/
def ask (s : Seed F) := showTo d s.1 (take i s)
/-- Read the pilot mode from the visible prompt (sec:intermediate). -/
def mode (v : Prompt F) := play d v.1
/-- Recover the local type bit (sec:intermediate). -/
def tag (v : Prompt F) : Bool := bit d v.2.1.2
/-- Read the visible address and challenge data (sec:intermediate). -/
def word (v : Prompt F) := v.2.2.1
/-- Read the transmitted direction (sec:intermediate). -/
def dir (v : Prompt F) := v.2.1.1
/-- Recover the requested affine line from the visible fields (sec:intermediate). -/
def atLine (v : Prompt F) : Lines F := ((word v).2.2.1,dir v)

omit [Field F] [Fintype F] in
/-- Extracting the prefix from a padded challenge recovers the specified values
(sec:intermediate). -/
lemma extracted (j : Step) (x : Past F j) (z : V F) : past j (extendPast j x z) = x := by
  funext i
  exact dif_pos i.isLt

#print axioms ask
#print axioms extracted
end MIPStar.GapFormal.ScalePrice.First.Slot
