import Connes.GapFormal.EncodingSquare

/-! costpacked.tex. All tests against the merged row and the middle row. -/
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

/-- Mismatch predicate for the two orientations of the tableau (sec:packed). -/
def test := Tableau.bad (face w false) (face w true) w.G w.p

/-- Represent all tests with the first role on the left (sec:packed). -/
lemma top (k : BKey) (h : FirstRow w true a u) (g : Ready w false k b v) :
    Match a b (fun x y => test w .one k (u x) (v y)) := by
  cases k with
  | one =>
    have p : test w .one .one = Panel.test11 (face w false) (face w true) := rfl
    rw [p]
    exact eleven w (v:=v) h g
  | two => exact tile h.1.snd (View.fst g)
  | three j => exact tile (fused (u:=u) h.1) (View.fst g)
  | ask => exact (data w true (u:=v) g h).flip
  | mirror => exact trivial_match
  | ref j => exact trivial_match

/-- Represent all tests with the second role on the left (sec:packed). -/
lemma middle (k : BKey) (h : View a (fun x => (u x).1.1)) (g : Ready w false k b v) :
    Match a b (fun x y => test w .two k (u x) (v y)) := by
  cases k with
  | one => exact tile h.fst g.1.snd
  | two => exact trivial_match
  | three j => exact tile (fused (u:=u) h) (View.snd g)
  | ask => exact trivial_match
  | mirror => exact trivial_match
  | ref j => exact block w false j (u:=u) (v:=v) h g

#print axioms top
#print axioms middle
end MIPStar.GapFormal.ScalePrice.Encoding
