import Connes.GapFormal.EncodingSides

/-! costpacked.tex. Storage over the full quadratic address grid. -/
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
open Lists (Row Rows Cell cells)
open Second (Point)
variable (i : Side) (k : Point K → Role L)

/-- The total cost over the address grid fits the local allowance (sec:packed). -/
def Within : Prop := ∑ t, Second.cost (k t) ≤ Second.budget

/-- A single local bank, including the case of a locally overfull address (sec:packed). -/
structure Store where
  input : Input F (Book F K) cells
  showAt : Within k → ∀ t, Ready w i (k t) input.bank (fun z => z t)

omit [Field K] in
/-- Convert a cost bound per slot into a bound on the total stored cells (sec:packed). -/
lemma fits (h : Within k) : ∑ t, Second.cost (k t) * 65536 ≤ cells := by
  rw [← sum_mul]
  unfold Within at h
  refine (Nat.mul_le_mul_right 65536 h).trans ?_
  decide

variable {w}

/-- Construct the book input for the entire address grid (sec:packed). -/
lemma load_book (s : w.d = switches w.e) : Nonempty (Store w i k) := by
  by_cases h : Within k
  · have e (t : Point K) := per_role w i s (k t)
    unfold Fits at e
    choose l g using e
    let d := Input.array l
    refine ⟨⟨⟨d.bank,d.legal,d.count.trans (fits k h)⟩,fun _ t => ?_⟩⟩
    exact g t (Input.array_at l d.has t)
  · let p : Book F K → Empty → F := fun _ _ => 0
    have j : Function.Surjective p := fun _ => ⟨0,funext fun u => u.elim⟩
    refine ⟨⟨project (Input.free Empty) p j ?_,fun k => (h k).elim⟩⟩
    simp

#print axioms fits
#print axioms load_book
end MIPStar.GapFormal.ScalePrice.Encoding
