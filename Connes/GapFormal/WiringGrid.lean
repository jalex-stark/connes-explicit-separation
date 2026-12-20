import Connes.GapFormal.WiringTab

/-! costcircuit.tex. Grid selector with n−1 multiplications and one fresh cell per sum. -/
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

include r in
/-- Multiply all entries of a nonempty array using one fewer product than entries (sec:packing). -/
lemma product {n : ℕ} {z : Fin (n+1) → X → F} (k : ∀ i, Seen a (z i)) :
    Can a (n*4) (fun b => Seen b (fun x => ∏ i, z i x)) := by
  induction n with
  | zero =>
    refine Can.pure fun b t => ((k 0).mono t).congr fun x => ?_
    exact (Fin.prod_univ_one (fun i => z i x)).symm
  | succ n ih =>
    rw [Nat.succ_mul]
    refine (ih (z:=fun i => z i.succ) (fun i => k i.succ)).seq ?_
    intro b l h
    refine (((k 0).mono l).mul r h).map ?_
    intro _ _ u
    exact u.congr fun x => (Fin.prod_univ_succ (fun i => z i x)).symm

include r in
/-- Compute the full grid selector with 153 stored sums and 152 products (sec:packing). -/
lemma grid {z u : X → V F} (h : View a u) (k : View a z) :
    Can a (153 + 152*4) (fun b => Seen b (fun x => mark (u x) (z x))) := by
  let t (i : Step) (x : X) := u x i + z x i
  have v := Can.each (R:=fun i b => Stored b (t i))
    (fun i => (((h.add k).atIndex i).seen.store))
  rw [Fintype.card_fin,mul_one] at v
  exact v.seq fun _ _ l => product r (n:=152) (z:=fun i x => 1+(t i x)^3)
    (fun i => (Seen.const _).add (l i).cube)

#print axioms product
#print axioms grid
end MIPStar.GapFormal.ScalePrice.Wiring
