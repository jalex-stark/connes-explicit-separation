import Connes.GapFormal.ReferencePivots

/-! costcircuit.tex. The active geometry block on a character. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Reference
open Finset Circuit First Feed
open First.Slot (Control Mode Side Prompt Geo Private Shared Pad)
open Wide (V Answer)
open First.Stage (Triple Packet Step Node)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
open Module (Dual)
open Wiring (Kind kind)

variable [Fintype F] [CharP F 2] (r : Root F)
variable {m : X → Mode} {t : X → Bool} {u : X → V F}

include r in
/-- Apply the geometry kernel to a character within the stated product budget (sec:packing). -/
lemma geometry_seen {l : X → Dual F (Local F)} (h : Knows a l)
    (v : Lookup a (fun x => (m x,t x))) (g : View a u) :
    Can a (1596*4) (fun b =>
      Applied b l (fun x => (geometry (m x) (t x) (u x)).ker)) := by
  have left : Knows a (fun x => main (l x)) := h.fst
  have right : Knows a (fun x => filler (l x)) := h.snd.snd.fst
  have k := ((masked r left v).pair (masked r right v)).pair (shift r left (v.map Prod.fst) g)
  refine k.map ?_
  rintro b p ⟨⟨l₁,l₂⟩,s⟩ z
  have w := ((l₁ z.1).sub (s.scale z.2.1)).add (((right z.2.2.1).mono p).sub (l₂ z.2.2.1))
  have y := w.add ((h (0,0,0,z.2.2.2)).mono p)
  exact (((h z).mono p).sub y).congr fun x => (split ..).symm

#print axioms geometry_seen
end MIPStar.GapFormal.ScalePrice.Reference
