import Connes.GapFormal.EncodingTop

/-! costpacked.tex. Third-row incidence and joint checks. -/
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

/-- Represent all tests with a third role on the left (sec:packed). -/
lemma bottom (i : Incidence.Label) (k : BKey) (h : View a (fun x => (u x).1.1))
    (g : Ready w false k b v) :
    Match a b (fun x y => test w (.three i) k (u x) (v y)) := by
  cases k with
  | one => exact tile h.fst (column w i (v:=v) g.1)
  | two => exact tile h.snd (column w i (v:=v) g)
  | three j => exact tile (fused (u:=u) h) (last w i (v:=v) g)
  | ask => exact trivial_match
  | mirror => exact trivial_match
  | ref j => exact trivial_match

/-- Represent all tests with the joint role on the left (sec:packed). -/
lemma ask (k : BKey) (h : Joint a u) (g : Ready w false k b v) :
    Match a b (fun x y => test w .ask k (u x) (v y)) := by
  cases k with
  | one => exact data w false (v:=v) h g
  | two => exact trivial_match
  | three j => exact trivial_match
  | ask => exact trivial_match
  | mirror =>
    have p : test w .ask .mirror = Panel.testM (face w false) := rfl
    rw [p]
    exact reflect w false (v:=v) h g
  | ref j =>
    have p : test w .ask (.ref j) = Panel.testJ (face w false) j := rfl
    rw [p]
    exact tag w false j (v:=v) h g

#print axioms bottom
#print axioms ask
end MIPStar.GapFormal.ScalePrice.Encoding
