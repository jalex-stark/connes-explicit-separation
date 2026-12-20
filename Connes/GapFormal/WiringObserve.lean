import Connes.GapFormal.WiringStamp

/-! costcircuit.tex. Linear observations of the reordered slot. -/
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
variable (d : Control F) {s : X → Slot.Seed F} (i : Side)

omit [Fintype F] [CharP F 2] in
/-- Recover all linear observations of the protocol seed (sec:packing). -/
lemma seed_view {v : X → Vault F} (h : View a v) : View a (fun x => seed (v x)) := by
  have y := h.snd.fst
  have z := h.snd.snd
  exact (y.fst.pair z.fst).pair ((h.fst.fst.pair
    (y.snd.fst.pair z.snd.fst.fst)).pair (h.fst.snd.pair (y.snd.snd.pair z.snd.fst.snd)))

omit [Fintype F] [CharP F 2] in
/-- Access the chosen player's private coordinates (sec:packing). -/
lemma private_view (h : View a s) : View a (fun x => Slot.take i (s x)) := by
  cases i
  · exact h.snd.fst
  · exact h.snd.snd

include r in
/-- Produce one local slot question from the seed and available controls (sec:packing). -/
lemma sampler (h : View a s) (k : Active a d s) :
    Can a (1029*4) (fun b => View b (fun x => Slot.ask d i (s x))) :=
  visit r d (k.1 i) (k.line d i) h.fst (private_view i h)

#print axioms seed_view
#print axioms sampler
end MIPStar.GapFormal.ScalePrice.Wiring
