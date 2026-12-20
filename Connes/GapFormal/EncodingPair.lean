import Connes.GapFormal.EncodingAgreement
import Connes.GapFormal.EncodingAccept

/-! costpacked.tex. Both addresses and the exact seven rows, including exceptions. -/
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

/-- Packing preserves acceptance by the full verifier (sec:packed). -/
lemma allow (u v : Book F K) (h : w.complete.V x y u v = true) :
    w.packed.V x y u v = true := by
  rw [packed_eq,h,ite_self]

/-- Every ordered pair is checked by cubic rows on its fixed two local layouts (sec:packed). -/
theorem compare_books :
    Nonempty (Agreement d.input e.input (fun u v => w.packed.V x y u v = true)) := by
  by_cases h : active w x y
  · apply enforce
    obtain ⟨f,g,l,r,t⟩ := accepted w x y d e h
    refine ⟨f,g,l,r,fun u v => ?_⟩
    change w.packed.V x y u v = true ↔ f u = g v
    rw [packed_eq,if_pos h]
    exact t u v
  · refine ⟨blank _ _ _ (fun u v => ?_)⟩
    rw [packed_eq,if_neg h]

#print axioms allow
#print axioms compare_books
end MIPStar.GapFormal.ScalePrice.Encoding
