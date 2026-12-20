import Connes.GapFormal.EncodingResidual

/-! costpacked.tex. Interpret a legal summary on the whole record space. -/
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

/-- A cubic expression for the summary, specified on the entire lawful image (sec:packed). -/
structure Lift (u : X → Record F) where
  read : Record F → Record F
  safe : ∀ j, Cubic (fun r => read r j)
  agree : ∀ r x, crop l r = l.bank.val x → read r = u x

/-- Extend the bank summary to an operation on full records (sec:packed). -/
lemma realize {u : X → Record F} (h : View l.bank u) : Nonempty (Lift l u) := by
  have g (i : Cell) := (h.atIndex i).seen
  unfold Seen at g
  choose f s k using g
  refine ⟨⟨fun r j => f j (crop l r),fun j => s j (loc l),?_⟩⟩
  intro r x p
  exact funext fun j => (congrArg (f j) p).trans (k j x)

variable {l} {u : X → Record F} (s : Lift l u)

/-- Reading a packed input reproduces the specified summary (sec:packed). -/
lemma Lift.honest (x : X) : s.read (pack l x) = u x :=
  s.agree _ _ (cropped l x)

/-- On a legal record the extended operation computes the decoded summary (sec:packed). -/
lemma Lift.correct [Nonempty X] (r : Record F) (h : residual l r = 0) :
    s.read r = u (decode l r) :=
  s.agree _ _ (decoded l r ((residual_iff l r).mp h))

#print axioms realize
#print axioms Lift.honest
#print axioms Lift.correct
end MIPStar.GapFormal.ScalePrice.Encoding
