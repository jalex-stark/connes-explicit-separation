import Connes.GapFormal.CircuitSplit

/-! costcircuit.tex. At most 2^n - 2 multiplications for all n-bit patterns. -/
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

/-- Count length n binary words (sec:packing). -/
lemma card_bits (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]

/-- Add one level of binary indicators to the pattern count (sec:packing). -/
private lemma count (n p : ℕ) :
    (2^(n+1)-2)*p + Fintype.card (Bits (n+1)) * p = (2^(n+2)-2)*p := by
  rw [card_bits,← add_mul]
  congr 1
  have : 0 < 2^n := by positivity
  rw [pow_succ 2 (n+1),pow_succ 2 n]
  omega

include r in
/-- Compute all pattern selectors with the shared suffix construction (sec:packing). -/
theorem patterns {p : ℕ} {z : X → Fin (n+1) → F} (e : Rate p z)
    (h : ∀ i, Seen a (fun x => z x i)) :
    Can a ((2^(n+1)-2)*p) (fun b => Patterns b z) := by
  induction n with
  | zero =>
    rw [show (2^(0+1)-2)*p = 0 by simp]
    refine Can.pure fun b l u => ?_
    exact (((h 0).mono l).gate (u 0)).congr fun x =>
      (Fin.prod_univ_one (fun i => First.gate (u i) (z x i))).symm
  | succ n ih =>
    rw [← count n p]
    exact (ih e.tail (fun i => h i.succ)).seq fun b k w =>
      expand r e ((h 0).mono k) w

#print axioms patterns
end MIPStar.GapFormal.ScalePrice.Circuit
