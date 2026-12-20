import Connes.GapFormal.EncodingBook

/-! costpacked.tex. All pointwise equalities share one row of the final record. -/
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

/-- The first of seven rows, expressed on legal inputs (sec:packed). -/
def Summary (a : Bank F X) (b : Bank F Y) (p : X → Y → Prop) :=
  ∃ u : X → Record F, ∃ v : Y → Record F, View a u ∧ View b v ∧
    ∀ x y, p x y ↔ u x = v y

/-- Assign distinct positions to a finite set that fits the available cells (sec:packed). -/
def place {I : Type} [Fintype I] (h : Fintype.card I ≤ cells) : I ↪ Cell :=
  (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb h)

/-- Combine all local comparisons into a single equality of summary rows (sec:packed). -/
lemma assemble {D : Type} [Fintype D] {q : D → X → Y → Bool}
    (n : Fintype.card (D × Lane) ≤ cells) (h : ∀ d, Match a b (q d)) :
    Summary a b (fun x y => ∀ d, q d x y = false) := by
  unfold Match at h
  choose f g l r t using h
  let m (x : X) (i : D × Lane) := f i.1 x i.2
  let w (y : Y) (i : D × Lane) := g i.1 y i.2
  refine ⟨fun x => pad (place n) (m x),fun y => pad (place n) (w y),?_,?_,?_⟩
  · exact pad_seen (place n) fun i => ((l i.1).atIndex i.2).seen
  · exact pad_seen (place n) fun i => ((r i.1).atIndex i.2).seen
  intro x y
  rw [equal]
  exact ⟨fun e => funext fun i => congrFun ((t i.1 x y).mp (e i.1)) i.2,
    fun e i => (t i x y).mpr (funext fun j => congrFun e (i,j))⟩

#print axioms place
#print axioms assemble
end MIPStar.GapFormal.ScalePrice.Encoding
