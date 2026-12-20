import Connes.GapFormal.EncodingBlocks

/-! costpacked.tex. Square summaries are affine functions of the two characters. -/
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

variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K] (w : Front F K)
variable {u : X → Raw F} {v : Y → Raw F}

omit [CharP F 2] [Algebra (ZMod 2) F] in
/-- Express disagreement on a square tile by a single comparison (sec:packed). -/
lemma tile {s : X → Board F} {t : Y → Board F} (h : View a s) (k : View b t) :
    Match a b (Tile.disagree s t) := by
  refine check Width.board (by decide) h k ?_
  simp only [Tile.disagree,decide_eq_false_iff_not,not_not,implies_true]

omit [CharP F 2] [Algebra (ZMod 2) F] [Fintype F] in
/-- Read the fused character from the first row (sec:packed). -/
lemma fused (h : View a (fun x => (u x).1.1)) :
    View a (fun x => Tile.fuse (u x).1.1) :=
  h.fst.add h.snd

/-- Read the joint character of the chosen plane (sec:packed). -/
lemma column (i : Incidence.Label) (g : View b (fun y => (v y).1.1)) :
    View b (fun y => (w.G.plane w.p i).joint (v y).1.1) :=
  g.linear (w.G.plane w.p i).joint

/-- Read the last square summary from its two character components (sec:packed). -/
lemma last (i : Incidence.Label) (g : View b (fun y => (v y).1.1)) :
    View b (fun y => (w.G.plane w.p i).offset + (w.G.plane w.p i).joint (v y).1.1) :=
  (View.const _).add (column w i g)

#print axioms tile
#print axioms fused
#print axioms column
#print axioms last
end MIPStar.GapFormal.ScalePrice.Encoding
