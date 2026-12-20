import Connes.GapFormal.SlotRemove

/-! costfirst.tex. Display maps for all three active modes on a fixed alias tape. -/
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

local notation "Dirs" => (U (Bearing F))
local notation "Pts" => (U (V F))
local notation "Pk" => (U (Packet F))
local notation "Pairs" => (U (First.Pair F))
local notation "Wts" => (U (First.Weight F))
local notation "Coin" => (U Bool)
variable (d : Control F) (i : Side) (h : High × High) (a : Tape F)

/-- Visible line prompt with the private unused fields fixed (sec:intermediate). -/
def lineAt (t : Bool) (x : Addr F) (l : Lines F) : Prompt F :=
  (castMode d a.1 .line,(l.2,castBit d h.1 t),
    single t x l.1 a.2.1.2.1,a.2.1.2.2)
/-- Visible full transcript prompt with the unused fields fixed (sec:intermediate). -/
def fullAt (t : Bool) (p : First.Pair F) (w : First.Weight F) (z : Packet F) : Prompt F :=
  (castMode d a.1 .full,(a.2.2,castBit d h.2 (facing i t)),(p,w,z),a.2.1.2.2)
/-- Visible prefix prompt revealing only earlier challenge coordinates (sec:intermediate). -/
def priorAt (t : Bool) (p : First.Pair F) (w : First.Weight F)
    (j : Step) (x : Past F j) : Prompt F :=
  (castMode d a.1 (.prior j),(a.2.2,castBit d h.2 (facing (!i) t)),
    masked j p w x a.2.1.2.1,a.2.1.2.2)

/-- Display the fields for a chosen mode and local line draw (sec:intermediate). -/
def display (z : Situ F) (m : Mode) (b : Bearing F) :=
  showTo d (common d h z) (chosen d a m b)

omit [Fintype F]
/-- Applying the same orientation switch twice restores the original bit (sec:intermediate). -/
lemma twice (t : Bool) : facing i (facing i t) = t := by cases i <;> simp [facing]

/-- Identify the displayed line prompt with the line through the shared point (sec:intermediate). -/
lemma line_display (z : Situ F) (b : Bearing F) :
    display d h a z .line b =
    lineAt d h a z.1 (key z.1 z.2.2.1) (through z.2.2.2.2.1 b) := by
  simp only [display,showTo,chosen,common,arrange,Equiv.coe_fn_mk,flag,cover,play_cast,
    bit_cast,raw,bearing,fill,tail,lineAt]
  rfl

/-- Identify the displayed full prompt with the shared transcript data (sec:intermediate). -/
lemma full_display (z : Situ F) (b : Bearing F) :
    display d h a z .full b = fullAt d i h a (facing i z.2.1) z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  simp [display,showTo,chosen,common,arrange,flag,cover,play_cast,raw,tail,fullAt,twice]

/-- Identify the displayed prefix prompt with the specified challenge prefix (sec:intermediate). -/
lemma prior_display (z : Situ F) (j : Step) (b : Bearing F) :
    display d h a z (.prior j) b =
    priorAt d i h a (facing (!i) z.2.1) z.2.2.1 z.2.2.2.1 j (past j z.2.2.2.2.1) := by
  simp [display,showTo,chosen,common,arrange,flag,cover,play_cast,raw,fill,tail,priorAt,twice]

#print axioms line_display
#print axioms full_display
#print axioms prior_display
end MIPStar.GapFormal.ScalePrice.First.Slot
