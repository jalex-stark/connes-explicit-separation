import Connes.GapFormal.ReferenceDual

/-! costcircuit.tex. Coordinate counts also work in the dual basis. -/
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

omit [CharP F 2] [Fintype F] in
/-- Expand a functional in the coordinates of a linear equivalence (sec:packing). -/
lemma expansion [Fintype I] [DecidableEq I] (d : A ≃ₗ[F] (I → F)) (z : A) (f : Dual F A) :
    f z = ∑ i, d z i * f (d.symm (Pi.single i 1)) := by
  conv_lhs => rw [← d.symm_apply_apply z,pi_eq_sum_univ' (d z)]
  simp only [map_sum,map_smul,smul_eq_mul]

omit [CharP F 2] [Fintype F] in
/-- Values on the coordinate basis determine all fixed evaluations (sec:packing). -/
lemma basis [Fintype I] [DecidableEq I] (d : A ≃ₗ[F] (I → F))
    (h : ∀ i, Seen a (fun x => l x (d.symm (Pi.single i 1)))) : Knows a l := by
  intro z
  exact (Seen.sum (u:=fun i x => d z i * l x (d.symm (Pi.single i 1)))
    (fun i => (h i).scale _)).congr fun _ => (expansion ..).symm

include r in
/-- Compute the functional switched by a selector using one product per coordinate (sec:packing). -/
lemma switch [Fintype A] {n : ℕ} (w : Width F A n)
    (h : Knows a l) {j : X → I} (v : Lookup a j) (p : I → Prop) :
    Can a (n*4) (fun b => Knows b (fun x => if p (j x) then l x else 0)) := by
  let d := coords w
  let e (i : Fin n) := d.symm (Pi.single i 1)
  let f i x := if p (j x) then l x (e i) else 0
  have g := Can.each (R:=fun i b => Seen b (f i))
    fun i => Wiring.scalar r v p (h (e i)) (Seen.const 0)
  rw [Fintype.card_fin] at g
  refine g.map fun b _ t => basis d fun i => (t i).congr fun x => ?_
  by_cases k : p (j x) <;> simp [k,f,e]

#print axioms basis
#print axioms switch
end MIPStar.GapFormal.ScalePrice.Reference
