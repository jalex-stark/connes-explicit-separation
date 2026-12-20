import Connes.GapFormal.ReferenceSlice

/-! costpacked.tex. Sum the slice evaluations to expose a whole pulled character. -/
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

open Incidence (Pairing)
variable (P : Pairing F (Board F)) {v : X → Board F}
variable {u : X → Query F} (i : Side) (j : Fin 3)

/-- Combine the local evaluations into the full pulled character (sec:packed). -/
lemma pulled (d : Control F)
    (h : ∀ k, Applied a (slice P v k) (fun x => (one d i).cut j (u x k))) :
    View a (fun x => P.pull ((plan d i).cut j (u x)) (v x)) := by
  intro l
  let z := P.form.symm l
  let w (x : X) := (plan d i).cut j (u x) z
  have g (k : J) := h k (z k)
  have t := Seen.sum (u:=fun k x => slice P v k x (w x k)) g
  refine t.congr fun x => ?_
  exact (rejoin P (w x) x).trans (evaluate P _ _ _).symm

variable [Fintype F] [Algebra (ZMod 2) F] [CharP F 2] (e : Frame F) (r : Root F)

include r in
/-- Attach the character to the reference prompt at the summed cost of all copies (sec:packed). -/
lemma attach (h : (Input.vec J (prompt e)).Has a u) (g : View a v) :
    Can a (65536 * 13702)
      (fun b => View b (fun x => P.pull ((plan (switches e) i).cut j (u x)) (v x))) := by
  have step (k : J) : Can a 13702 (fun b =>
      Applied b (slice P v k) (fun x => (one (switches e) i).cut j (u x k))) := by
    have hq := Input.vec_at (prompt e) h k
    refine (selectors e r hq).seq (n:=2836*4) fun b hb m => ?_
    have gx := ((full e).get hq).snd.fst.fst
    exact cut r (switches e) i j ((slice_known P g k).mono hb) m (gx.mono hb)
  have s := Can.each (R:=fun k b =>
    Applied b (slice P v k) (fun x => (one (switches e) i).cut j (u x k))) step
  have nk : Fintype.card J = 65536 := Fintype.card_fin 65536
  rw [nk] at s
  exact s.map fun _ _ t => pulled P i j (switches e) t

#print axioms pulled
#print axioms attach
end MIPStar.GapFormal.ScalePrice.Reference
