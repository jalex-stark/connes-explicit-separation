import Connes.GapFormal.ReferenceInput
import Connes.GapFormal.FeedExists

/-! costpacked.tex. Restrict storage to the fields used by the prompt. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Encoding
open Finset Circuit Feed First
open First.Slot (Control Side Prompt)
open Tableau (Role AKey BKey)
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}


variable {m n : ℕ} {A B : Type} (l : Input F A m)

/-- Unused fields can have arbitrary values. They contribute no cells (sec:packed). -/
def project (p : B → A) (k : Function.Surjective p) (h : m ≤ n) : Input F B n where
  bank := l.bank.pull p
  legal := l.legal.pull _ k
  count := l.count.trans h

/-- Read the projected input from a larger layout (sec:packed). -/
lemma from_project {p : B → A} {k : Function.Surjective p} {h : m ≤ n} {z : X → B}
    (r : (project l p k h).Has a z) : l.Has a (fun x => p (z x)) := r

/-- There are 65,536 old slots (sec:packed). -/
lemma slots : Fintype.card Feed.J = 65536 := Fintype.card_fin _

variable [Fintype F]
omit [Field F]

/-- Field width of the array of old prompts (sec:packed). -/
lemma query : Width F (Query F) (900*65536) := Width.prompt.vec slots
/-- Field width of the array of old answers (sec:packed). -/
lemma reply : Width F (Reply F) (460*65536) := Width.answer.vec slots
/-- Field width of the array of old receipts (sec:packed). -/
lemma receipt : Width F (Receipt F) (3*65536) := Width.receipt.vec slots
/-- Combine the query and board widths for a label (sec:packed). -/
lemma label : Width F (Query F × Board F) (3600*65536) := query.pair Width.board
/-- Combine the widths of two boards for a word (sec:packed). -/
lemma word : Width F (Board F × Board F) (5400*65536) := Width.board.pair Width.board

#print axioms project
#print axioms from_project
#print axioms query
#print axioms label
#print axioms word
end MIPStar.GapFormal.ScalePrice.Encoding
