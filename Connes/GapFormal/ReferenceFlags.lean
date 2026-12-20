import Connes.GapFormal.ReferenceFocus

/-! costcircuit.tex. A deliberate overestimate for the smaller flag block. -/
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

variable {A B C : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] {l k : X → Dual F A}
variable [Fintype F] [CharP F 2] (r : Root F)

include r in
/-- Sum the costs over all possible selector values to obtain one controlled action
(sec:packing). -/
lemma byClass [Fintype A] [Fintype I] {n : ℕ} (w : Width F A n)
    (h : Knows a l) {j : X → I} (v : Lookup a j) (g : I → A →ₗ[F] A) :
    Can a (Fintype.card I * (n*4)) (fun b => Applied b l (fun x => g (j x))) := by
  let d (i : I) (x : X) : Dual F A := if j x = i then l x else 0
  have t (i : I) : Can a (n*4) (fun b => Knows b (d i)) :=
    switch r w h v (· = i)
  refine (Can.each (R:=fun i b => Knows b (d i)) t).map ?_
  intro b _ f z
  refine (Seen.sum (u:=fun i x => d i x (g i z)) fun i => f i _).congr ?_
  intro x
  rw [sum_eq_single (j x)]
  · simp [d]
  · exact fun i _ ne => by simp [d,Ne.symm ne]
  · simp

/-- Fix one mode for each kind of flag action (sec:packing). -/
def representative : Kind → Mode
  | .line => .line
  | .full => .full
  | .prior => .prior 0
  | .skip => .skip

omit [Fintype F] [CharP F 2] in
/-- The middle block depends only on the kind of mode (sec:packing). -/
lemma flag_eq (i : Side) (m : Mode) :
    middle (F:=F) i (representative (kind m)) = middle i m := by
  cases m <;> rfl

include r in
/-- Bound the flag cost using the four mode kinds (sec:packing). -/
lemma middle_seen {m : X → Mode} {l : X → Dual F (Flags F)}
    (i : Side) (h : Knows a l) (v : Lookup a m) :
    Can a (1240*4) (fun b => Applied b l (fun x => (middle i (m x)).ker)) := by
  have t := byClass r Width.flags h (v.map kind)
    (fun k => (middle i (representative k)).ker)
  rw [Wiring.kinds] at t
  simp only [flag_eq] at t
  exact t

#print axioms byClass
#print axioms middle_seen
end MIPStar.GapFormal.ScalePrice.Reference
