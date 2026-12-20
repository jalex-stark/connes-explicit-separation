import Connes.GapFormal.WiringTerms

/-! costcircuit.tex. Eight weighted terms and two final selector products. -/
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
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) {z : X → V F} {p : X → Pair F}
local notation "↑₂" => (algebraMap (ZMod 2) F)
variable {y : X → F} {w : X → First.Weight F}

/-- Require both weighted payload values to be available (sec:packing). -/
def Outputs (a : Bank F X) (r : Root F) (e : Frame F) (c : Check)
    (p : X → Pair F) (w : X → First.Weight F) (z : X → V F) (y : X → F) :=
  ∀ d, Seen a (fun x => payload r e c d (p x) (w x) (z x) (y x))

/-- Compute one payload from four weighted terms and the selector (sec:packing). -/
lemma one_output (h : Terms a r e c p z y) (k : View a w)
    (m : Seen a (fun x => mark (w x).1 (z x))) (d : Bool) :
    Can a (5*4) (fun b =>
      Seen b (fun x => payload r e c d (p x) (w x) (z x) (y x))) := by
  let f i x := (w x).2 i
  let g i x := First.terms r e c d (p x) (z x) (y x) i
  have u := Seen.products r (u:=f) (v:=g) (fun i => (k.snd.atIndex i).seen) (h d)
  rw [show Fintype.card First.Index = 4 by simp [First.Index]] at u
  exact u.seq (n:=4) fun b l t => (m.mono l).mul r
    (Seen.sum (u:=fun i x => f i x * g i x) t)

/-- Compute both payloads using ten field products (sec:packing). -/
lemma both_outputs (h : Terms a r e c p z y) (k : View a w)
    (m : Seen a (fun x => mark (w x).1 (z x))) :
    Can a (10*4) (fun b => Outputs b r e c p w z y) := by
  have u := Can.each (R:=fun d b => Seen b
    (fun x => payload r e c d (p x) (w x) (z x) (y x))) (one_output r e c h k m)
  rw [Fintype.card_bool] at u
  exact u

#print axioms both_outputs
end MIPStar.GapFormal.ScalePrice.Wiring
