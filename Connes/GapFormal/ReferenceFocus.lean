import Connes.GapFormal.ReferenceGeometry

/-! costcircuit.tex. Embed the active fields into the padded geometry block. -/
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

/-- The focused kernel replaces the selected block and preserves the rest (sec:packing). -/
lemma down (f : Access F A B) (g : Access F B C) (w : A) :
    (f.down g).ker w = w - f.put (f.get w) + f.put (g.ker (f.get w)) := by
  simp only [Access.ker_app,Access.down,LinearMap.comp_apply,map_sub]
  abel

/-- Lift a known action on the selected block to the ambient character (sec:packing). -/
lemma focused (f : Access F A B) {g : X → Access F B C}
    (h : Knows a l) (k : Applied a (fun x => (l x).comp f.put) (fun x => (g x).ker)) :
    Applied a l (fun x => (f.down (g x)).ker) := by
  intro v
  refine ((h (v - f.put (f.get v))).add (k (f.get v))).congr fun x => ?_
  simp only [LinearMap.comp_apply,down,map_add]

variable [Fintype F] [CharP F 2] (r : Root F)
variable {m : X → Mode} {t : X → Bool} {u : X → V F}

variable {q : X → Prompt F} (d : Control F) (i : Side)

include r in
/-- Apply the geometry kernel in the third padded block (sec:packing). -/
lemma third_seen {l : X → Dual F (Details F)} (h : Knows a l)
    (v : Lookup a (fun x => (Slot.mode d (q x),Slot.tag d (q x))))
    (g : View a (fun x => Slot.dir (q x))) :
    Can a (1596*4) (fun b => Applied b l (fun x =>
      (third d i (q x).1 (q x).2.1).ker)) := by
  let p := focus (F:=F) i
  have t := geometry_seen r (h.comp p.put) v g
  exact t.map fun _ k j => focused (focus i)
    (g:=fun x => geometry (Slot.mode d (q x)) (Slot.tag d (q x)) (Slot.dir (q x)))
    (h.mono k) j

#print axioms focused
#print axioms third_seen
end MIPStar.GapFormal.ScalePrice.Reference
