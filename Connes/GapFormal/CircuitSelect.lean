import Connes.GapFormal.CircuitBits

/-! costcircuit.tex. Actual selectors from the 11-bit and 1-bit aliases. -/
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
open First (Bit Frame Root binary)
open Feed (Bits)
variable [Algebra (ZMod 2) F] {e : Frame F}
local notation "↑₂" => (algebraMap (ZMod 2) F)

variable [Fintype F] [CharP F 2] (r : Root F)
open First.Slot (Mode play bit)
open Feed (switches)

include r in
/-- Tabulate all patterns on a selected collection of basis bits (sec:packing). -/
lemma Unpacked.table (h : Unpacked e a f) {n : ℕ} (j : Fin (n+1) → Fin 18) :
    Can a (2^(n+1)-2) (fun b => Lookup b (fun x i => e.equivFun (f x) (j i))) := by
  let y (x : X) (i : Fin (n+1)) := e.equivFun (f x) (j i)
  let z (x : X) (i : Fin (n+1)) := ↑₂ (y x i)
  have k : Rate 1 z := by
    refine Or.inr ⟨rfl,fun x i => ?_⟩
    rcases binary (y x i) with t|t <;> simp [z,t]
  have u := patterns r k (a:=a) (fun i => h (j i))
  rw [mul_one] at u
  refine u.map fun b _ v => Lookup.indicators fun i => (v i).congr ?_
  intro x
  exact First.pattern_exact i (y x)

include r in
/-- Compute the pilot lookup with 2046 extra cells (sec:packing). -/
lemma Unpacked.pilot (h : Unpacked e a f) :
    Can a 2046 (fun b => Lookup b (fun x => play (switches e) (f x))) := by
  refine (h.table r (n:=10) (fun i => Feed.partitionBits 11 7 rfl (.inl i))).map ?_
  exact fun _ _ u => u.map (First.Slot.kind ∘ Feed.code11)

include r in
/-- Read the flag lookup without an extra cell (sec:packing). -/
lemma Unpacked.flag (h : Unpacked e a f) :
    Can a 0 (fun b => Lookup b (fun x => bit (switches e) (f x))) := by
  refine (h.table r (n:=0) (fun i => Feed.partitionBits 1 17 rfl (.inl i))).map ?_
  exact fun _ _ u => u.map Feed.code1

#print axioms Unpacked.pilot
#print axioms Unpacked.flag
end MIPStar.GapFormal.ScalePrice.Circuit
