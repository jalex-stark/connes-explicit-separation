import Connes.GapFormal.WiringShift

/-! costcircuit.tex. Two multiplications select the observed type field. -/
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

variable {w : X → Shared F} {p : X → Private F} (d : Control F)

include r in
/-- Choose one of the three candidate flag entries using two products (sec:packing). -/
lemma flag_seen (l : Lookup a (fun x => Slot.play d (p x).1))
    (h : View a w) (k : View a p) :
    Can a 8 (fun b => Seen b (fun x => Slot.flag d (w x) (p x))) := by
  have u := scalar r l (· = .skip) k.snd.fst.snd.seen h.fst.snd.seen
  refine u.seq (n:=4) fun b hb s =>
    (scalar r (l.mono hb) (· = .line) (h.fst.fst.seen.mono hb) s).map ?_
  intro c _ f
  refine f.congr fun x => ?_
  unfold Slot.flag
  cases Slot.play d (p x).1 <;> simp

include r in
/-- Compute the full local question using 1029 field products (sec:packing). -/
lemma visit (l : Lookup a (fun x => Slot.play d (p x).1))
    (q : Lookup a (fun x => (kind (Slot.play d (p x).1),Slot.bit d (w x).1.1)))
    (h : View a w) (k : View a p) :
    Can a (1029*4) (fun b => View b (fun x => Slot.showTo d (w x) (p x))) := by
  refine ((flag_seen r d l h k).pair (cover_seen r d l q h k)).map fun b t f => ?_
  have z := k.mono t
  exact z.fst.pair ((z.snd.fst.fst.pair f.1.view).pair (f.2.pair z.snd.snd.snd.snd))

#print axioms flag_seen
#print axioms visit
end MIPStar.GapFormal.ScalePrice.Wiring
