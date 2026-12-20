import Connes.GapFormal.EncodingSeven

/-! costpacked.tex. Exact completeness and detection of every rejected decoded pair. -/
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
variable (l : Input F X cells) (m : Input F Y cells)
variable [Nonempty X] [Nonempty Y] (p : X → Y → Prop)

/-- One pair of addresses, with decoding fixed independently of that pair (sec:packed). -/
structure Agreement where
  A : Record F → Rows F
  B : Record F → Rows F
  ca : Safe A
  cb : Safe B
  yes : ∀ x y, p x y → A (pack l x) = B (pack m y)
  check : ∀ u v, A u = B v → p (decode l u) (decode m v)

/-- Overfull pairs have all seven discrepancies identically zero (sec:packed). -/
def blank (h : ∀ x y, p x y) : Agreement l m p where
  A _ := 0
  B _ := 0
  ca _ := Cubic.const 0
  cb _ := Cubic.const 0
  yes _ _ _ := rfl
  check _ _ _ := h _ _

/-- Enforce the summary and both sets of legality checks by seven cubic rows (sec:packed). -/
lemma enforce (h : Summary l.bank m.bank p) : Nonempty (Agreement l m p) := by
  obtain ⟨u,v,g,k,t⟩ := h
  obtain ⟨s⟩ := realize l g
  obtain ⟨r⟩ := realize m k
  refine ⟨⟨fun x => seven (s.read x) (residual l x) 0,
    fun y => seven (r.read y) 0 (residual m y),
    safe s.safe (residual_cubic l) (fun _ _ => Cubic.const 0),
    safe r.safe (fun _ _ => Cubic.const 0) (residual_cubic m),?_,?_⟩⟩
  · intro x y e
    exact same.mpr ⟨(s.honest x).trans (((t x y).mp e).trans (r.honest y).symm),
      (residual_iff l _).mpr (honest _ _),((residual_iff m _).mpr (honest _ _)).symm⟩
  intro x y e
  obtain ⟨d,f,j⟩ := same.mp e
  exact (t _ _).mpr ((s.correct x f).symm.trans (d.trans (r.correct y j.symm)))

#print axioms blank
#print axioms enforce
end MIPStar.GapFormal.ScalePrice.Encoding
