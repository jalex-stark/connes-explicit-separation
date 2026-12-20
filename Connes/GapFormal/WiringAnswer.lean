import Connes.GapFormal.WiringGrid

/-! costcircuit.tex. Interpolated symbol indicators and the fourth power legality test. -/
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

variable {y : X → F}
variable [Algebra (ZMod 2) F]

/-- Make all answer selectors and the legality polynomial available (sec:packing). -/
def Values (a : Bank F X) (r : Root F) (y : X → F) :=
  (∀ j, Seen a (fun x => 1+(y x+r.sym j)^3)) ∧ Seen a (fun x => phi (y x))

include r in
omit [Algebra (ZMod 2) F] in
/-- Compute the fourth power test using two field products (sec:packing). -/
lemma fourth (h : Seen a y) : Can a 8 (fun b => Seen b (fun x => phi (y x))) := by
  refine (h.mul r h).seq (n:=4) fun b l s => ?_
  refine (s.mul r s).map fun c k t => (t.add ((h.mono l).mono k)).congr fun x => ?_
  unfold phi
  ring

/-- Compute the four answer indicators and legality test with twelve cells (sec:packing). -/
lemma values (h : Seen a y) : Can a 12 (fun b => Values b r y) := by
  let z (j : Fin 4) x := y x+r.sym j
  have u := Can.each (R:=fun j b => Stored b (z j))
    (fun j => (h.add (Seen.const (r.sym j))).store)
  exact (u.pair (fourth r h)).map fun _ _ k =>
    ⟨fun j => (Seen.const _).add (k.1 j).cube,k.2⟩

#print axioms fourth
#print axioms values
end MIPStar.GapFormal.ScalePrice.Wiring
