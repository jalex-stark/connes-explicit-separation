import Connes.GapFormal.EncodingBottom

/-! costpacked.tex. Mirror and reference rows, then every ordered pair. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Encoding
open Finset Circuit Feed First
open First.Slot (Control Side Prompt)
open Tableau (Role AKey BKey)
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}

variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K] (w : Front F K)
variable {u : X → Raw F} {v : Y → Raw F}

/-- Represent all tests with the mirror role on the left (sec:packed). -/
lemma echo (k : BKey) (h : View a (fun x => (u x).1.2)) (g : Ready w false k b v) :
    Match a b (fun x y => test w .mirror k (u x) (v y)) := by
  cases k with
  | ask =>
    have p : test w .mirror .ask = (fun a b => Panel.testM (face w true) b a) := rfl
    rw [p]
    exact (reflect w true (u:=v) (v:=u) g h).flip
  | _ => exact trivial_match

/-- Represent all tests with a reference role on the left (sec:packed). -/
lemma ref (i : Fin 3) (k : BKey) (h : RefRow w true i a u) (g : Ready w false k b v) :
    Match a b (fun x y => test w (.ref i) k (u x) (v y)) := by
  cases k with
  | two =>
    have p : test w (.ref i) .two = (fun a b => Panel.testX (face w true) i b a) := rfl
    rw [p]
    exact (block w true i (u:=v) g h).flip
  | ask =>
    have p : test w (.ref i) .ask = (fun a b => Panel.testJ (face w true) i b a) := rfl
    rw [p]
    exact (tag w true i (u:=v) g h).flip
  | _ => exact trivial_match

/-- Both endpoints compute their own leaf of exactly the test selected on this pair (sec:packed). -/
theorem paired (j : AKey) (k : BKey) (h : Ready w true j a u) (g : Ready w false k b v) :
    Match a b (fun x y => test w j k (u x) (v y)) := by
  cases j with
  | one => exact top w k (u:=u) h g
  | two => exact middle w k (u:=u) h g
  | three i => exact bottom w i k (u:=u) h g
  | ask => exact ask w k (u:=u) h g
  | mirror => exact echo w k (u:=u) h g
  | ref i => exact ref w i k (u:=u) h g

#print axioms echo
#print axioms ref
#print axioms paired
end MIPStar.GapFormal.ScalePrice.Encoding
