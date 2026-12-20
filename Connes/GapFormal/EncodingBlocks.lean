import Connes.GapFormal.EncodingJoint

/-! costcircuit.tex. Joint tag and both reference comparisons. -/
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

open Connes.Dinur.BridgeHybrid (mismatch)
variable (i : Side) (j : Fin 3)

/-- Read any requested head of the plan (sec:packing). -/
lemma heads {z : X → Query F} (h : View a z) :
    View a (fun x => (plan w.d i).head j (z x)) := by
  apply View.array
  intro k
  have t := h.atIndex k
  fin_cases j
  · exact View.const 0
  · exact t.fst.pair (View.const 0)
  · exact t.fst.pair (t.snd.fst.pair (View.const 0))

/-- Represent the joint tag check as a comparison (sec:packing). -/
lemma tag (h : Joint a u) (g : RefRow w i j b v) :
    Match a b (fun x y => Panel.testJ (face w i) j (u x) (v y)) := by
  refine check label le_rfl
    ((heads w i j h.1.fst).pair (h.1.snd.linear (w.p.pull ((plan w.d i).piece j))))
    (g.1.fst.pair g.2) ?_
  intro x y
  simp only [Panel.testJ,Travel.checkJ,mismatch,decide_eq_false_iff_not,not_not]
  rfl

/-- Represent the reference block check as a comparison (sec:packing). -/
lemma block (h : View a (fun x => (u x).1.1)) (g : RefRow w i j b v) :
    Match a b (fun x y => Panel.testX (face w i) j (u x) (v y)) := by
  refine check Width.board (by decide)
    (h.snd.linear (w.p.pull ((plan w.d i).piece j)))
    (g.1.snd.linear (w.p.pull ((plan w.d i).piece j))) ?_
  intro x y
  simp only [Panel.testX,Travel.checkX,mismatch,decide_eq_false_iff_not,not_not]
  rfl

#print axioms heads
#print axioms tag
#print axioms block
end MIPStar.GapFormal.ScalePrice.Encoding
