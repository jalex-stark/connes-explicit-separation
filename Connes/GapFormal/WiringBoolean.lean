import Connes.GapFormal.WiringNonzero

/-! costcircuit.tex. Binary product for ORs of nonzero tests. -/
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

variable {n : ℕ}

omit [Fintype F] [CharP F 2] in
/-- The product of binary field elements is binary (sec:packing). -/
lemma prod_bits {f : I → F} [Fintype I] (h : ∀ i, f i ^ 2 = f i) :
    (∏ i, f i)^2 = ∏ i, f i := by
  rw [← prod_pow]
  exact prod_congr rfl fun i _ => h i

include r in
omit [Fintype F] in
/-- Multiply a nonempty family of bits with one cell per multiplication (sec:packing). -/
lemma binary_product {z : Fin (n+1) → X → F} (h : ∀ i, Seen a (z i))
    (k : ∀ i x, z i x ^ 2 = z i x) :
    Can a n (fun b => Seen b (fun x => ∏ i, z i x)) := by
  induction n with
  | zero =>
    refine Can.pure fun b l => ((h 0).mono l).congr fun x => ?_
    exact (Fin.prod_univ_one (fun i => z i x)).symm
  | succ n ih =>
    have t := ih (z:=fun i => z i.succ) (fun i => h i.succ) (fun i => k i.succ)
    refine t.seq (n:=1) fun b l u => ?_
    have g := ((h 0).mono l).bitMul r u (k 0) (fun x => prod_bits fun i => k i.succ x)
    exact g.map fun _ _ w => w.congr fun x => (Fin.prod_univ_succ (fun i => z i x)).symm

omit [Fintype F] [CharP F 2] in
/-- Use the all-zero indicator to test whether a vector is nonzero (sec:packing). -/
lemma detect {u : X → Fin (n+1) → F}
    (h : Seen a (fun x => ∏ i, if u x i = 0 then (1:F) else 0)) :
    Lookup a (fun x => decide (u x ≠ 0)) := by
  refine Lookup.bool (((Seen.const 1).sub h).congr fun x => ?_)
  by_cases e : u x = 0
  · simp [e]
  obtain ⟨i,k⟩ := Function.ne_iff.mp e
  rw [prod_eq_zero (mem_univ i) (if_neg k),sub_zero,decide_eq_true e,if_pos rfl]

#print axioms binary_product
#print axioms detect
end MIPStar.GapFormal.ScalePrice.Wiring
