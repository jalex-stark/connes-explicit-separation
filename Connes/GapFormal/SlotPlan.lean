import Connes.GapFormal.ArcIdeal

/-! costfirst.tex. A pilot is a whole field entry. Prefix aliases occur three times each. -/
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


/-- Pilot choices for a line, a full transcript, a prefix stage or a skipped test
(sec:intermediate). -/
inductive Mode
  | line
  | full
  | prior (j : Step)
  | skip
  deriving DecidableEq, Fintype

/-- The line choice witnesses nonemptiness of the pilot type (sec:intermediate). -/
instance : Nonempty Mode := ⟨.line⟩
/-- Pilot codes with three copies of each prefix stage (sec:intermediate). -/
abbrev Codes := Fin 730 ⊕ Fin 425 ⊕ (Fin 3 × Step) ⊕ Fin 434
/-- Additional bits of the field entry after selecting a pilot code (sec:intermediate). -/
abbrev Extra := Fin 128
/-- Remaining bits of a flag entry after selecting its Boolean value (sec:intermediate). -/
abbrev High := Fin (2^17)
/-- Choices within each pilot class and the unused pilot bits (sec:intermediate). -/
abbrev Alias := Fin 730 × Fin 425 × Fin 3 × Fin 434 × Extra

/-- Bijections splitting field values into pilot and flag data (sec:intermediate). -/
structure Control (F : Type) where
  pilot : F ≃ Codes × Extra
  flag : F ≃ Bool × High

/-- Interpret a pilot code as a test mode (sec:intermediate). -/
def kind : Codes → Mode
  | .inl _ => .line
  | .inr (.inl _) => .full
  | .inr (.inr (.inl (_,j))) => .prior j
  | .inr (.inr (.inr _)) => .skip

/-- Select a code of the requested mode using the supplied choices (sec:intermediate). -/
def ticket (a : Alias) : Mode → Codes
  | .line => .inl a.1
  | .full => .inr (.inl a.2.1)
  | .prior j => .inr (.inr (.inl (a.2.2.1,j)))
  | .skip => .inr (.inr (.inr a.2.2.2.1))

variable (d : Control F)

/-- Read the mode of a pilot field element (sec:intermediate). -/
def play (x : F) := kind (d.pilot x).1
/-- Encode a chosen mode as a field element using the extra choices (sec:intermediate). -/
def castMode (a : Alias) (m : Mode) := d.pilot.symm (ticket a m,a.2.2.2.2)
/-- Read the Boolean part of a flag entry (sec:intermediate). -/
def bit (x : F) := (d.flag x).1
/-- Encode a flag bit together with the remaining bits (sec:intermediate). -/
def castBit (i : High) (b : Bool) := d.flag.symm (b,i)

omit [Field F] [Fintype F]

/-- The pilot recovers the encoded mode (sec:intermediate). -/
lemma play_cast (a : Alias) (m : Mode) : play d (castMode d a m) = m := by
  simp only [play,castMode,Equiv.apply_symm_apply]
  cases m <;> rfl

/-- The flag recovers the encoded bit (sec:intermediate). -/
lemma bit_cast (a : High) (b : Bool) : bit d (castBit d a b) = b := by
  simp [bit,castBit]

/-- There are exactly 2048 pilot codes (sec:intermediate). -/
lemma count : Fintype.card Codes = 2048 := by
  simp only [Codes,Step,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod]

#print axioms play_cast
#print axioms bit_cast
#print axioms count
end MIPStar.GapFormal.ScalePrice.First.Slot
