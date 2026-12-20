import Connes.GapFormal.WiringHorner

/-! costcircuit.tex. Stage selection paid even at inactive modes. -/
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
variable {m n : X → Mode} {z : X → V F} {k : X → Stage.Report F} {y : X → Answer F}

/-- Read the selected prefix stage with a default for other modes (sec:packing). -/
def stage : Mode → Step
  | .prior i => i
  | _ => 0

include r in
/-- Select one field entry by an available lookup (sec:packing). -/
lemma select [Fintype I] {j : X → I} (h : Lookup a j)
    {v : X → I → F} (k : View a v) :
    Can a (Fintype.card I * 4) (fun b => Seen b (fun x => v x (j x))) := by
  let f (i : I) (x : X) : F := if i = j x then 1 else 0
  have g := Seen.products r (u:=f) (v:=fun i x => v x i)
    (fun i => h (fun u => if i = u then 1 else 0)) (fun i => (k.atIndex i).seen)
  refine g.map fun _ _ t =>
    (Seen.sum (u:=fun i x => f i x * v x i) t).congr fun x => ?_
  simp [f,ite_mul]

omit [Fintype F] [CharP F 2] in
/-- Extract all chain coordinates by a linear map (sec:packing). -/
lemma chain (l : View a y) : View a (fun x => Slot.chain (y x)) :=
  (View.array fun i => l.atIndex (Slot.slot (.inl i))).pair
    (View.array fun j => l.atIndex (Slot.slot (.inr j)))

omit [Fintype F] [CharP F 2] in
/-- Extract the short coefficient report by a linear map (sec:packing). -/
lemma prev (l : View a y) : View a (fun x => Slot.report (y x)) :=
  View.array fun i => l.atIndex (Slot.front i)

include r in
/-- Select the adjacent claims and hash using three arrays of 153 entries (sec:packing). -/
lemma full (l : View a y) (h : Lookup a n) :
    Can a (459*4) (fun b => View b (fun x => Stage.triple (stage (n x)) (Slot.chain (y x)))) := by
  let t := Slot.chain ∘ y
  have u := select r (h.map stage) (v:=fun x i => (t x).1 i.castSucc)
    (View.array fun i => (chain l).fst.atIndex _)
  have v := select r (h.map stage) (v:=fun x i => (t x).1 i.succ)
    (View.array fun i => (chain l).fst.atIndex _)
  have w := select r (h.map stage) (chain l).snd
  exact ((u.pair v).pair w).map fun _ _ k => (k.1.1.view.pair k.1.2.view).pair k.2.view

#print axioms select
#print axioms full
end MIPStar.GapFormal.ScalePrice.Wiring
