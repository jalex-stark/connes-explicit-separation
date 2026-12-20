import Connes.GapFormal.ReferenceFlags

/-! costcircuit.tex. The full controlled kernel and then any one block. -/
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

variable [Fintype F] [CharP F 2] (r : Root F)
variable {q : X → Prompt F} (d : Control F) (i : Side)
    {l : X → Dual F (Vault F)}

include r in
/-- Combine the geometry and flag costs for the full kernel (sec:packing). -/
lemma kernel_seen (h : Knows a l)
    (v : Lookup a (fun x => (Slot.mode d (q x),Slot.tag d (q x))))
    (g : View a (fun x => Slot.dir (q x))) :
    Can a (2836*4) (fun b => Applied b l (fun x => (one d i).kern (q x))) := by
  have s := middle_seen r i h.snd.fst (v.map Prod.fst)
  have t := third_seen r d i h.snd.snd v g
  refine (s.pair t).map ?_
  rintro b hb ⟨x,y⟩
  have z := (h.fst.mono hb).comp (pilot i).ker
  exact Applied.prod (f:=l) (A:=Sides F) (B:=Flags F × Details F)
    (p:=fun _ => (pilot (F:=F) i).ker)
    (q:=fun u => ((second d i (q u).1).ker).prodMap
      (third d i (q u).1 (q u).2.1).ker) z
        (Applied.prod (f:=fun u => (l u).comp (LinearMap.inr F (Sides F)
        (Flags F × Details F))) x y)

include r in
/-- The same budget suffices for each single cut (sec:packing). -/
theorem cut (j : Fin 3) (h : Knows a l)
    (v : Lookup a (fun x => (Slot.mode d (q x),Slot.tag d (q x))))
    (g : View a (fun x => Slot.dir (q x))) :
    Can a (2836*4) (fun b => Applied b l (fun x => (one d i).cut j (q x))) := by
  refine (kernel_seen r d i h v g).map fun b _ k => ?_
  exact fun z => k ((one d i).piece j z)

#print axioms kernel_seen
#print axioms cut
end MIPStar.GapFormal.ScalePrice.Reference
