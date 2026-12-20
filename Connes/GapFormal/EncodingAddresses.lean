import Connes.GapFormal.EncodingPair

/-! costpacked.tex. Fix the local encoders before constructing the comparison for a pair. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Encoding
open Finset Circuit Feed
open First hiding Record
open First.Slot (Control Side Prompt)
open Tableau (Role AKey BKey)
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}

open Lists (Row Rows Cell cells)
open Second (Point)
open SumTest (Record Cubic)
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K] (w : Front F K)
variable (s : w.d = switches w.e)

/-- Fix Alice's layout from her address alone (sec:packed). -/
def alice (x : Second.X K) : Store w true (left w x) :=
  Classical.choice (load_book true _ s)

/-- Fix Bob's layout from his address alone (sec:packed). -/
def bob (y : Second.Y K) : Store w false (right w y) :=
  Classical.choice (load_book false _ s)

/-- Choose comparison rules for the two already fixed layouts (sec:packed). -/
def rules (x : Second.X K) (y : Second.Y K) :
    Agreement (alice w s x).input (bob w s y).input
      (fun u v => w.packed.V x y u v = true) :=
  Classical.choice (compare_books w x y (alice w s x) (bob w s y))

/-- All complete answers can be encoded independently with identical checked rows (sec:packed). -/
lemma mirrors [DecidableEq F] :
    Mirrors (fun x y u v => decide ((rules w s x y).A u = (rules w s x y).B v)) := by
  obtain ⟨Z,D,_,S,l,r,f,g,h⟩ := w.honest
  refine ⟨Z,D,inferInstance,S,l,r,
    fun x a => pack (alice w s x).input (f x a),
    fun y b => pack (bob w s y).input (g y b),?_⟩
  intro x y a b k
  apply decide_eq_true
  exact (rules w s x y).yes _ _ (allow w x y _ _ (h x y a b k))

#print axioms rules
#print axioms mirrors
end MIPStar.GapFormal.ScalePrice.Encoding
