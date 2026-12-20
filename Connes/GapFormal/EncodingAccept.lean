import Connes.GapFormal.EncodingGrid

/-! costpacked.tex. The first row detects the exact acceptance of the entire power. -/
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
variable (x : Second.X K) (y : Second.Y K)
variable (d : Store w true (left w x)) (e : Store w false (right w y))

/-- The summary equality agrees with acceptance of the full power on active pairs (sec:packed). -/
lemma accepted (h : active w x y) :
    Summary d.input.bank e.input.bank (fun u v => w.complete.V x y u v = true) := by
  have t (i : Point K) := paired w (left w x i) (right w y i)
    (d.showAt h.1 i) (e.showAt h.2 i)
  have r := assemble (q:=fun i (u v : Book F K) =>
    test w (left w x i) (right w y i) (u i) (v i))
    (capacity w) t
  obtain ⟨m,n,g,j,k⟩ := r
  exact ⟨m,n,g,j,fun u v => (full_iff w x y u v).trans (k u v)⟩

#print axioms accepted
end MIPStar.GapFormal.ScalePrice.Encoding
