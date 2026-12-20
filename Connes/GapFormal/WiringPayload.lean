import Connes.GapFormal.WiringWeight

/-! costcircuit.tex. Both weighted H values from raw data for the 11 comparison. -/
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

/-- Preserve both payload outputs after adding cells (sec:packing). -/
lemma Outputs.mono (h : Outputs a r e c p w z y) (l : a ≤ b) :
    Outputs b r e c p w z y := fun d => (h d).mono l

/-- One four-cell interpolation table and two multiplication gates give all answer functions, so
this part fits in 29 of the allowed 64 products (sec:packing). -/
lemma interpolation (h : Tables a r e c p z) (k : View a w)
    (m : Seen a (fun x => mark (w x).1 (z x))) (t : Seen a y) :
    Can a (29*4) (fun b => Outputs b r e c p w z y) := by
  refine (values r t).seq (n:=26*4) ?_
  intro b l j
  refine (terms r e c (h.mono r e c l) j).seq (n:=10*4) ?_
  intro d u s
  exact both_outputs r e c s (k.mono (l.trans u)) (m.mono (l.trans u))

/-- Build both payloads with a shared grid selector and comparison tables (sec:packing). -/
lemma packed_values (v : ∀ i, Stored a (fun x => z x i)) (h : (pair e).Has a p)
    (k : View a w) (t : Seen a y) :
    Can a (153 + 8601*4) (fun b => Outputs b r e c p w z y) := by
  have u : View a z := View.fields fun i => (v i).seen
  refine ((compare r e c v h).pair (grid r k.fst u)).seq (n:=29*4) ?_
  exact fun _ l f => interpolation r e c f.1 (k.mono l) f.2 (t.mono l)

#print axioms interpolation
#print axioms packed_values
end MIPStar.GapFormal.ScalePrice.Wiring
