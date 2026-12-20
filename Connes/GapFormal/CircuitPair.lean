import Connes.GapFormal.CircuitLookup

/-! costcircuit.tex. Combining previously indexed classes with one AND per joint class. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

variable {a b c : Bank F X} {f g : X → F}
variable {u : X → I} {v : X → J}

variable [Fintype I] [Fintype J] [CharP F 2] (r : First.Root F)

include r in
/-- Multiply the two class indicators for each joint lookup value (sec:packing). -/
lemma Lookup.pair (h : Lookup a u) (k : Lookup a v) :
    Can a (Fintype.card I * Fintype.card J) (fun b => Lookup b (fun x => (u x,v x))) := by
  let t (p : I × J) (x : X) : F := if p = (u x,v x) then 1 else 0
  have step (p : I × J) : Can a 1 (fun b => Seen b (t p)) := by
    let l (i : I) : F := if p.1 = i then 1 else 0
    let d (j : J) : F := if p.2 = j then 1 else 0
    have g := (h l).bitMul r (k d) (by intro x; unfold l; split <;> simp)
      (by intro x; unfold d; split <;> simp)
    refine g.map fun _ _ w => w.congr fun x => ?_
    simp only [t,l,d,Prod.ext_iff]
    by_cases e : p.1 = u x <;> by_cases f : p.2 = v x <;> simp [e,f]
  have s := Can.each (R:=fun p b => Seen b (t p)) step
  rw [Fintype.card_prod,mul_one] at s
  exact s.map fun _ _ t => Lookup.indicators t

#print axioms Lookup.pair
end MIPStar.GapFormal.ScalePrice.Circuit
