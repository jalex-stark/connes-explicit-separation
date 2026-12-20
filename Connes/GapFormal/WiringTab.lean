import Connes.GapFormal.WiringLetters

/-! costcircuit.tex. One product per first word per table component. -/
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
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) {z : X → V F} {p : X → Pair F}
local notation "↑₂" => (algebraMap (ZMod 2) F)
variable {y : X → F} {w : X → First.Weight F}

/-- Require all comparison tables for both roles, bits and candidate answers (sec:packing). -/
def Tables (a : Bank F X) (r : Root F) (e : Frame F) (c : Check)
    (p : X → Pair F) (z : X → V F) :=
  ∀ d i j, Seen a (fun x => tab r e c d i (p x) (z x) j)

/-- Compute one table entry with 128 field products (sec:packing). -/
lemma tab_one (l : FlagsAt a r e (fun x => (p x).1) z)
    (k : FlagsAt a r e (fun x => (p x).2) z) (d : Bool) (i : Fin 2) (j : Fin 4) :
    Can a (128*4) (fun b => Seen b (fun x => tab r e c d i (p x) (z x) j)) := by
  let t u (x : X) := ∑ v, First.flags r e (p x).2 (z x) v * ↑₂ (c.bit d i u v j)
  have h (u : Fin 128) : Seen a (t u) := by
    refine Seen.sum (u:=fun v x => First.flags r e (p x).2 (z x) v * ↑₂ (c.bit d i u v j))
      (fun v => ((k v).scale _).congr fun x => mul_comm _ _)
  have s := Seen.products r (u:=fun u x => First.flags r e (p x).1 (z x) u) (v:=t) l h
  exact s.map fun _ _ q => Seen.sum (u:=fun u x => First.flags r e (p x).1 (z x) u * t u x) q

/-- Compute all comparison tables from both sets of indicators (sec:packing). -/
lemma tab_all (l : FlagsAt a r e (fun x => (p x).1) z)
    (k : FlagsAt a r e (fun x => (p x).2) z) :
    Can a (2048*4) (fun b => Tables b r e c p z) := by
  let R (j : Bool × Fin 2 × Fin 4) b :=
    Seen b (fun x => tab r e c j.1 j.2.1 (p x) (z x) j.2.2)
  have h := Can.each (R:=R) (fun j => tab_one r e c l k j.1 j.2.1 j.2.2)
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin] at h
  exact h.map fun _ _ t d i j => t (d,i,j)

/-- Combine question evaluation and table construction with shared intermediate values
(sec:packing). -/
lemma compare (v : ∀ i, Stored a (fun x => z x i)) (k : (pair e).Has a p) :
    Can a ((6120+2300)*4) (fun b => Tables b r e c p z) :=
  (tables r e v k).seq (n:=2048*4) fun _ _ h => tab_all r e c h.1 h.2

#print axioms tab_all
#print axioms compare
end MIPStar.GapFormal.ScalePrice.Wiring
