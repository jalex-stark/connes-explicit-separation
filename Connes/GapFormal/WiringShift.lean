import Connes.GapFormal.WiringMerge

/-! costcircuit.tex. Form and enable the private shift only for line mode. -/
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
/-- Compute and conditionally apply the private line translation (sec:packing). -/
lemma shift_seen (l : Lookup a m) (h : View a s) (f : Seen a y) (k : View a u) :
    Can a (306*4) (fun b => View b (fun x => shifted (m x) (s x) (y x) (u x))) := by
  refine (scaled r (Width.arr 153) f k).seq (n:=153*4) ?_
  intro b hb g
  have v := h.mono hb
  have z := v.snd.snd.fst
  have d := choose r (Width.arr 153) (l.mono hb) (fun i => kind i = .line) (z.sub g) z
  refine d.map fun c hc p => ((v.fst.mono hc).pair
    ((v.snd.fst.mono hc).pair (p.pair (v.snd.snd.snd.mono hc)))).congr ?_
  intro x
  by_cases e : kind (m x) = .line <;> simp [shifted,e]

variable {w : X → Shared F} {p : X → Private F} (d : Control F)

include r in
/-- Compute the displayed geometry from shared and private fields (sec:packing). -/
lemma cover_seen (l : Lookup a (fun x => Slot.play d (p x).1))
    (q : Lookup a (fun x => (kind (Slot.play d (p x).1),Slot.bit d (w x).1.1)))
    (h : View a w) (k : View a p) :
    Can a (1027*4) (fun b => View b (fun x => Slot.cover d (w x) (p x))) := by
  have z := shift_seen r l h.snd k.snd.snd.fst.seen k.snd.fst.fst
  refine z.seq (n:=721*4) ?_
  intro b hb g
  have v := merge_seen r (l.mono hb) (q.mono hb) g (k.snd.snd.snd.fst.mono hb)
  exact v.map fun _ _ f => f.congr (fun x => covers d (w x) (p x))

#print axioms cover_seen
end MIPStar.GapFormal.ScalePrice.Wiring
