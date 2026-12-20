import Connes.GapFormal.WiringPayload

/-! costcircuit.tex. Variable evaluation by Horner's rule, fixed evaluation for free. -/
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

open Wire (evalAt evaluate)
variable {n : ℕ} {t : X → F}

omit [Fintype F] [CharP F 2] in
/-- Express an evaluation by its constant term and the tail polynomial (sec:packing). -/
lemma recur (s : F) (v : Fin (n+2) → F) :
    evalAt s v = v 0 + evalAt s (Fin.tail v) * s := by
  rw [evaluate,evaluate,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,← mul_assoc,← sum_mul]
  rfl

omit [Fintype F] [CharP F 2] in
/-- Evaluate at a fixed field element using only linear observations (sec:packing). -/
lemma fixed (s : F) {v : X → Fin (n+1) → F} (k : View a v) :
    Seen a (fun x => evalAt s (v x)) := by
  simp only [evaluate]
  exact Seen.sum (u:=fun i x => v x i * s^i.val) fun i =>
    ((k.atIndex i).seen.scale _).congr fun x => mul_comm _ _

include r in
/-- Evaluate at a variable argument using Horner's recurrence (sec:packing). -/
lemma horner (h : Seen a t) {v : X → Fin (n+1) → F} (k : View a v) :
    Can a (n*4) (fun b => Seen b (fun x => evalAt (t x) (v x))) := by
  induction n with
  | zero =>
    refine Can.pure fun _ l => (((k.atIndex 0).seen).mono l).congr fun x => ?_
    rw [evaluate,Fin.sum_univ_one,Fin.val_zero,pow_zero,mul_one]
  | succ n ih =>
    have u : View a (fun x => Fin.tail (v x)) :=
      View.array fun i => k.atIndex i.succ
    rw [Nat.succ_mul]
    refine (ih u).seq fun b d e => ?_
    refine (e.mul r (h.mono d)).map fun c f g => ?_
    exact ((((k.atIndex 0).seen).mono (d.trans f)).add g).congr fun x => (recur ..).symm

#print axioms fixed
#print axioms horner
end MIPStar.GapFormal.ScalePrice.Wiring
