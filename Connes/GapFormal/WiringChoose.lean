import Connes.GapFormal.WiringSupply

/-! costcircuit.tex. A multiplexer requires at most one field product per coordinate. -/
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
variable {A B : Type} [AddCommGroup A] [Module F A] [Fintype A]
    [AddCommGroup B] [Module F B] [Fintype B]
    {j : X → I} {u v : X → A} {f g : X → F} {n : ℕ}

include r in
/-- Select one of two scalars with one field product (sec:packing). -/
lemma scalar (h : Lookup a j) (p : I → Prop) (s : Seen a f) (t : Seen a g) :
    Can a 4 (fun b => Seen b (fun x => if p (j x) then f x else g x)) := by
  have k := h (fun i => if p i then 1 else 0)
  refine (k.mul r (s.sub t)).map fun b l z => (z.add (t.mono l)).congr ?_
  intro x
  by_cases e : p (j x) <;> simp [e]

include r in
/-- Multiply a vector by a variable scalar in field coordinates (sec:packing). -/
lemma scaled (w : Width F A n) (s : Seen a f) (t : View a u) :
    Can a (n*4) (fun b => View b (fun x => f x • u x)) := by
  let e := coords w
  have z := t.linear e.toLinearMap
  have k := Seen.products r (u:=fun _ : Fin n => f) (v:=fun i x => e (u x) i)
    (fun _ => s) (fun i => (z.atIndex i).seen)
  rw [Fintype.card_fin] at k
  refine k.map fun b _ h => ?_
  have q : View b (fun x => f x • e (u x)) := View.fields h
  exact (q.linear e.symm.toLinearMap).congr fun x =>
    (map_smul e.symm _ _).trans (congrArg (f x • ·) (e.symm_apply_apply _))

include r in
/-- Choose between two vectors with one product per field coordinate (sec:packing). -/
lemma choose (w : Width F A n) (h : Lookup a j) (p : I → Prop) (s : View a u) (t : View a v) :
    Can a (n*4) (fun b => View b (fun x => if p (j x) then u x else v x)) := by
  have k := h (fun i => if p i then 1 else 0)
  refine (scaled r w k (s.sub t)).map fun b l z => (z.add (t.mono l)).congr ?_
  intro x
  by_cases e : p (j x) <;> simp [e]

#print axioms scalar
#print axioms scaled
#print axioms choose
end MIPStar.GapFormal.ScalePrice.Wiring
