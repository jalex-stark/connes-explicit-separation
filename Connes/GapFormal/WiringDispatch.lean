import Connes.GapFormal.WiringActive

/-! costcircuit.tex. Seven candidate outputs or the zero record. -/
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


/-- Seven possible nontrivial comparison outputs (sec:packing). -/
inductive Branch where
  | point
  | payload (d : Bool)
  | last
  | first
  | triple
  | reply
  deriving Fintype, DecidableEq

/-- Count the seven candidate outputs (sec:packing). -/
lemma branches : Fintype.card Branch = 7 := by decide

/-- Choose a branch or no comparison from the two modes and type bits (sec:packing). -/
def route (i t o : Bool) : Kind → Kind → Option Branch
  | .line,.line => some .point
  | .line,.full => if t = Slot.facing (!i) o then some (.payload t) else none
  | .full,.line => if t = Slot.facing i o then some .last else none
  | .full,.full => some .first
  | .full,.prior => some .triple
  | .prior,.full => some .reply
  | _,_ => none

/-- Read a candidate triple with a zero default (sec:packing). -/
def lookup (f : Branch → Triple F) : Option Branch → Triple F
  | none => 0
  | some j => f j

/-- Express branch selection as a sum of masked values (sec:packing). -/
lemma look (f : Branch → Triple F) (w : Option Branch) :
    (∑ j, if w = some j then f j else 0) = lookup f w := by
  cases w <;> simp [lookup]

variable [Fintype F] [CharP F 2] (r : Root F)

include r in
/-- Select the three coordinates of a branch using 21 products (sec:packing). -/
lemma dispatch {t : X → Option Branch} {f : X → Branch → Triple F}
    (h : Lookup a t) (k : ∀ j, View a (fun x => f x j)) :
    Can a (21*4) (fun b => View b (fun x => lookup (f x) (t x))) := by
  let v (j : Branch) (x : X) : Triple F := if t x = some j then f x j else 0
  have c (j) : Can a (3*4) (fun b => View b (v j)) := by
    refine (choose r Width.receipt h (· = some j) (k j) (View.const 0)).map ?_
    exact fun _ _ p => p.congr fun x => by by_cases e : t x = some j <;> simp [v,e]
  have u := Can.each (R:=fun j b => View b (v j)) c
  rw [branches] at u
  exact u.map fun _ _ l => (View.sum (z:=v) l).congr fun x => look _ _

#print axioms dispatch
end MIPStar.GapFormal.ScalePrice.Wiring
