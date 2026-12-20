import Connes.GapFormal.WiringCover

/-! costcircuit.tex. Exactly 721 products for the geometry selectors. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wiring
open Finset Circuit First Feed
open First.Slot (Control Mode Side Prompt Geo Private Shared Pad)
open Wide (V Answer)
open First.Stage (Triple Packet Step Node)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}

variable [Fintype F] [CharP F 2] (r : Root F)
variable {m : X → Mode} {t : X → Bool} {s v : X → Geo F} {u : X → V F} {y : X → F}

include r in
/-- Select the challenge coordinates using 153 field products (sec:packing). -/
lemma choose_z (l : Lookup a m) (h : View a s) (k : View a v) :
    Can a (153*4) (fun b => View b (fun x i =>
      if shown i (m x) then (s x).2.2.1 i else (v x).2.2.1 i)) := by
  let R (i : Step) b := Seen b (fun x =>
    if shown i (m x) then (s x).2.2.1 i else (v x).2.2.1 i)
  have g := Can.each (R:=R) fun i => scalar r l (shown i)
    (h.snd.snd.fst.atIndex i).seen (k.snd.snd.fst.atIndex i).seen
  exact g.map fun _ _ f => View.fields f

include r in
/-- Assemble the geometry fields with 721 products (sec:packing). -/
lemma merge_seen (l : Lookup a m) (q : Lookup a (fun x => (kind (m x),t x)))
    (h : View a s) (k : View a v) :
    Can a (721*4) (fun b => View b (fun x => merge (m x) (t x) (s x) (v x))) := by
  have u := choose r Width.addr q (address false) h.fst.fst k.fst.fst
  have f := choose r Width.addr q (address true) h.fst.snd k.fst.snd
  have w := choose r Width.weight l sharedWeight h.snd.fst k.snd.fst
  have z := choose_z r l h k
  have y := choose r (Width.arr 69) l (· = .full) h.snd.snd.snd k.snd.snd.snd
  refine ((u.pair f).pair (w.pair (z.pair y))).map fun b _ g => ?_
  have last : View b (fun x => if m x = .full then (s x).2.2.2 else (v x).2.2.2) := by
    refine g.2.2.2.congr fun x => ?_
    by_cases e : m x = .full <;> simp [e]
  exact (g.1.1.pair g.1.2).pair (g.2.1.pair (g.2.2.1.pair last))

#print axioms merge_seen
end MIPStar.GapFormal.ScalePrice.Wiring
