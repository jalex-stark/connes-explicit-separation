import Connes.GapFormal.WiringLift

/-! costcircuit.tex. All seven bits and all 128 word indicators share each quadratic. -/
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

/-- Require access to every question indicator for a given address and point (sec:packing). -/
def FlagsAt (a : Bank F X) (r : Root F) (e : Frame F) (p : X → Addr F) (z : X → V F) :=
  ∀ j, Seen a (fun x => First.flags r e (p x) (z x) j)

/-- Share the lifted quadratic evaluations across all 128 letter indicators (sec:packing). -/
lemma letters (v : ∀ i, Stored a (fun x => z x i)) (k : (word e).Has a p) :
    Can a ((3060+126)*4) (fun b => FlagsAt b r e p z) := by
  have u := Can.each (R:=fun t b => Seen b (fun x => First.value r e (p x) (z x) t))
    (lifted r e v k)
  rw [Fintype.card_fin] at u
  refine u.seq (n:=126*4) ?_
  intro b _ h
  let g (x : X) := pointBit r e (p x) (z x)
  have l (i) : Seen b (fun x => g x i) :=
    Seen.sum (u:=fun t x => frob F t (e.traceDual (seven i))*First.value r e (p x) (z x) t)
      (fun t => (h t).scale _)
  exact (patterns r (n:=6) (z:=g) (p:=4) (Or.inl rfl) l).map
    fun _ _ t i => t (Hash.rename.symm i)

variable {p' : X → Pair F}

/-- Fourteen letter extensions and their two indicator tables (sec:packing). -/
lemma tables (v : ∀ i, Stored a (fun x => z x i)) (k : (pair e).Has a p') :
    Can a ((6120+252)*4) (fun b =>
      FlagsAt b r e (fun x => (p' x).1) z ∧ FlagsAt b r e (fun x => (p' x).2) z) :=
  (letters r e v k.fst).pair (letters r e v k.snd)

#print axioms letters
#print axioms tables
end MIPStar.GapFormal.ScalePrice.Wiring
