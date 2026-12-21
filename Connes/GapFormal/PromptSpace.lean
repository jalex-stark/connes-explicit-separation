import Connes.GapFormal.FromRecovery

/-! Dinur/paper/costpacked.tex, costreuse.tex and costscaleprice.tex.
Alphabets of a single trial. No role for the trial mixture, slot number
or unrevealed parameters is included in a prompt. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wire
open Signal Moving Connes.Dinur SecantRun Finset
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
open scoped Classical

/-- Index in the list of linear weights on the discrepancy array (sec:packed). -/
abbrev Weight := Fin (2^86)
/-- The full player sees one common list index for all 18 hashes (sec:packed). -/
abbrev Index := Fin (2^21)
/-- Alphabet of a nine-bit tag (sec:packed). -/
abbrev Nine := Fin 512
/-- Alphabet of a seven-bit digest entry (sec:packed). -/
abbrev Seven := Fin 128
/-- The 29-bit list index and the shared nine-bit key component (sec:packed). -/
abbrev BatchKey := Fin (2^29) × Nine

/-- Eighteen-dimensional point over the evaluation field (sec:packed). -/
abbrev Point (F : Type) := Fin 18 → F
/-- A direction coordinate and seventeen intercepts (sec:packed). -/
abbrev Line (F : Type) := Point F
/-- Two unrestricted point vectors together with a batch key (sec:packed). -/
abbrev Batch (F : Type) := Point F × Point F × BatchKey
/-- Full continuation point and common report hash index (sec:packed). -/
abbrev Packet (F : Type) := Point F × Index
/-- Disjoint union of the original address alphabets (sec:packed). -/
abbrev Site (X Y : Type) := X ⊕ Y
/-- Orientation, both addresses and the discrepancy weight index (sec:packed). -/
abbrev Pair (X Y : Type) := Bool × X × Y × Weight
/-- Coordinates of a continuation preceding the selected stage (sec:packed). -/
abbrev Past (F : Type) (j : Fin 18) := Fin j.val → F
/-- A stage number and its dependent prefix (sec:packed). -/
abbrev Short (F : Type) := Σ j : Fin 18, Past F j

/-- Format-tagged disjoint union. The line contains a direction index and 17 intercepts. The
batch has two unrestricted vectors and a key (sec:packed). -/
abbrev Prompt (X Y F : Type) :=
  (Site X Y × Line F) ⊕ (Site X Y × Batch F) ⊕
  (Pair X Y × Packet F) ⊕ (Pair X Y × Short F)

/-- A single line addressed to the left player witnesses nonemptiness. -/
scoped instance {X Y F : Type} [Nonempty X] [Nonempty F] : Nonempty (Prompt X Y F) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨u⟩ := ‹Nonempty F›
  exact ⟨.inl (.inl x, fun _ => u)⟩

/-- Fifteen coefficients of a degree-at-most-fourteen line answer (sec:packed). -/
abbrev Word (F : Type) := Fin 15 → F
/-- Twelve compressed entries of seven bits each (sec:packed). -/
abbrev Digest := Fin 12 → Seven
/-- Nineteen successive claims and eighteen nine-bit tags (sec:packed). -/
abbrev Chain (F : Type) := (Fin 19 → F) × (Fin 18 → Nine)
/-- Fifty-seven coefficients of a degree-at-most-fifty-six report (sec:packed). -/
abbrev Report (F : Type) := Fin 57 → F

/-- Only one component is read and encoded per prompt (sec:packed). -/
abbrev Reply (F : Type) := Word F × Digest × Chain F × Report F

variable {X Y F : Type} [Fintype X] [Fintype Y] [Fintype F]
/-- Form a line prompt at the stated address (sec:packed). -/
def line (i : Site X Y) (w : Line F) : Prompt X Y F := .inl (i,w)
/-- Form a keyed batch prompt at the stated address (sec:packed). -/
def batch (i : Site X Y) (b : Batch F) : Prompt X Y F := .inr (.inl (i,b))
/-- Send the full continuation at a chosen ordered pair (sec:packed). -/
def full (t : Pair X Y) (r : Packet F) : Prompt X Y F := .inr (.inr (.inl (t,r)))
/-- Send only the stage and past continuation at a chosen pair (sec:packed). -/
def short (t : Pair X Y) (j : Fin 18) (u : Past F j) : Prompt X Y F :=
  .inr (.inr (.inr (t,⟨j,u⟩)))

/-- Address selected by the orientation bit (sec:packed). -/
def front (t : Pair X Y) : Site X Y := if t.1 then .inr t.2.2.1 else .inl t.2.1
/-- Reverse the orientation without changing the addresses or weight (sec:packed). -/
def back (t : Pair X Y) : Pair X Y := (!t.1,t.2)

/-- Extract the local address at which a prompt is answered (sec:packed). -/
def site : Prompt X Y F → Site X Y
  | .inl z => z.1
  | .inr (.inl z) => z.1
  | .inr (.inr (.inl z)) => front z.1
  | .inr (.inr (.inr z)) => front z.1

/-- Assign the eighteen prefix stages consecutive format indices (sec:packed). -/
def stage (j : Fin 18) : Format := ⟨j.val+3,by omega⟩

/-- Classify a visible prompt into its physical encoding format (sec:packed). -/
def kind : Prompt X Y F → Format
  | .inl z => z.1.elim (fun _ => 0) (fun _ => 21)
  | .inr (.inl z) => z.1.elim (fun _ => 1) (fun _ => 22)
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr z)) => stage z.2.1

/-- Restrict a continuation point to the coordinates preceding a stage (sec:packed). -/
def past (j : Fin 18) (u : Point F) : Past F j := fun i => u ⟨i.val,lt_trans i.isLt j.isLt⟩

/-- Splice a fixed past with a fresh challenge suffix and hash index (sec:packed). -/
def join (j : Fin 18) (u : Point F) (z : Packet F) : Packet F :=
  (fun i => if i < j then u i else z.1 i,z.2)

omit [Fintype F] in
/-- Splicing leaves the visible past unchanged (sec:packed). -/
theorem past_join (j : Fin 18) (u : Point F) (z : Packet F) :
    past j (join j u z).1 = past j u := by
  funext i
  exact if_pos i.isLt

omit [Fintype F] in
/-- Splicing takes the current challenge from the fresh suffix (sec:packed). -/
lemma now (j : Fin 18) (u : Point F) (z : Packet F) : (join j u z).1 j = z.1 j :=
  if_neg (lt_irrefl _)

end MIPStar.GapFormal.ScalePrice.Wire
