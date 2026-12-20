import Connes.GapFormal.WiringFlag

/-! costcircuit.tex. Seventeen squarings and seventeen products detect nonzero entries. -/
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

variable {f : X → F}

omit [CharP F 2] [Fintype F] in
/-- The square and multiply step advances the exponent by one binary digit (sec:packing). -/
private lemma next (x : F) (n : ℕ) :
    x^(2^(n+1)-1) * x^(2^(n+1)-1) * x = x^(2^(n+2)-1) := by
  rw [← pow_add,← pow_succ]
  congr 1
  have : 0 < 2^(n+1) := by positivity
  rw [pow_succ 2 (n+1)]
  omega

include r in
/-- Compute a power with exponent one less than a power of two by repeated squaring and
multiplication (sec:packing). -/
lemma raise (h : Seen a f) (n : ℕ) :
    Can a (n*8) (fun b => Seen b (fun x => f x ^ (2^(n+1)-1))) := by
  induction n with
  | zero =>
    exact Can.pure fun _ k => (h.mono k).congr fun x => by simp
  | succ n ih =>
    rw [Nat.succ_mul]
    refine ih.seq fun b hb g => ?_
    refine (g.mul r g).seq (n:=4) fun c hc t => ?_
    exact (t.mul r (h.mono (hb.trans hc))).map fun _ _ u => u.congr (fun x => next (f x) n)

include r in
/-- Test for a nonzero element using the field size and 34 products (sec:packing). -/
lemma nonzero (q : Fintype.card F = 2^18) (h : Seen a f) :
    Can a (34*4) (fun b => Lookup b (fun x => decide (f x ≠ 0))) := by
  refine (raise r h 17).map fun _ _ k => Lookup.bool (k.congr ?_)
  intro x
  change f x ^ (2^18-1) = _
  by_cases e : f x = 0
  · simp [e]
  simp only [decide_eq_true_eq,if_pos e,← q]
  exact FiniteField.pow_card_sub_one_eq_one _ e

#print axioms nonzero
end MIPStar.GapFormal.ScalePrice.Wiring
