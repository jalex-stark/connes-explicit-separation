import Connes.GapFormal.WiringTail

/-! costfirst.tex. Free lifted coordinates and the 170-product value. -/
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
variable [Algebra (ZMod 2) F] (e : Frame F) {z : X → V F} {p : X → Addr F}
local notation "↑₂" => (algebraMap (ZMod 2) F)

omit [Fintype F] [CharP F 2] in
omit [Algebra (ZMod 2) F] in
/-- Compute either bit extractor from a stored input (sec:intermediate). -/
lemma split {f : X → F} (k : Stored a f) (i : Fin 2) :
    Seen a (fun x => splitBit r i (f x)) := by
  have l : Seen a (fun x => Root.low (f x)) := k.sq.add k.seen
  unfold splitBit
  by_cases h : i = 0
  · simp only [if_pos h]
    exact k.seen.add (l.scale r.val)
  simpa only [if_neg h] using l

omit [Fintype F] in
/-- Read a lifted coordinate as a linear combination of extracted bits (sec:intermediate). -/
lemma coord (v : ∀ i, Stored a (fun x => z x i)) (t : Fin 18) (i : Axis) :
    Seen a (fun x => liftCoord r e (z x) t i) :=
  Seen.sum (u:=fun j x => frob F t (e j) * input r (z x) i j)
    (fun j => (split r (v _) (First.part j).2).scale _)

/-- Evaluate one Frobenius lift using 170 field products (sec:intermediate). -/
lemma lifted (v : ∀ i, Stored a (fun x => z x i)) (k : (word e).Has a p) (t : Fin 18) :
    Can a (170*4) (fun b => Seen b (fun x => First.value r e (p x) (z x) t)) := by
  have h := eval_tail r (d:=fun x => (liftAddr (p x) t).2) (z:=fun x => liftCoord r e (z x) t)
    (fun i => (group_at e k.snd.fst i).raised (frob F t))
    (fun i => (group_at e k.snd.snd i).raised (frob F t)) (coord r e v t)
  exact h.map fun _ l w => (((Input.unpacked k.fst).raised (frob F t)).mono l).add w

#print axioms coord
#print axioms lifted
end MIPStar.GapFormal.ScalePrice.Wiring
