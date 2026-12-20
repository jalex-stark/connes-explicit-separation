import Connes.GapFormal.CircuitAnd

/-! costcircuit.tex. Split each pattern into two with one product. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

variable {a b c : Bank F X} {f g : X → F}
variable [CharP F 2] [Fintype F] (r : First.Root F)
open First (Bit pattern)
open Feed (Bits)
variable {n : ℕ}

omit [Fintype F] [CharP F 2] in
/-- Factor a pattern selector into its leading bit selector and a suffix (sec:packing). -/
lemma pattern_cons (u : Bits (n+1)) (y : Fin (n+1) → F) :
    pattern u y = First.gate (u 0) (y 0) * pattern (Fin.tail u) (Fin.tail y) := by
  rw [pattern,Fin.prod_univ_succ]
  rfl

omit [Fintype F] [CharP F 2] in
/-- Compute either linear bit selector from the given field expression (sec:packing). -/
lemma Seen.gate (h : Seen a f) (i : Bit) : Seen a (fun x => First.gate i (f x)) := by
  by_cases k : i = 0
  · simp only [First.gate,k,if_true]
    exact (const _).add h
  simpa only [First.gate,if_neg k] using h

omit [Fintype F] in
/-- A pattern on binary inputs is itself binary (sec:packing). -/
lemma bit_pattern (u : Bits n) (y : Fin n → F) (e : ∀ i, y i ^ 2 = y i) :
    pattern u y ^ 2 = pattern u y := by
  rw [pattern,← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  unfold First.gate
  split
  · rw [add_sq,e,one_pow,show (2:F) = 0 by simpa using CharP.cast_eq_zero F 2]
    ring
  exact e i

omit [Fintype F] [CharP F 2] in
/-- Compute both child selectors using one product and a subtraction (sec:packing). -/
lemma Seen.children (h : Seen a g) (k : Seen a (fun x => f x * g x)) (t : Bit) :
    Seen a (fun x => First.gate t (f x) * g x) := by
  by_cases e : t = 0
  · simp only [First.gate,e,if_true,add_mul,one_mul]
    exact h.add k
  simpa only [First.gate,if_neg e] using k

#print axioms bit_pattern
#print axioms Seen.children
end MIPStar.GapFormal.ScalePrice.Circuit
