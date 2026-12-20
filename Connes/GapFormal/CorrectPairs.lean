import Connes.GapFormal.CorrectPlane

/-! costdirections.tex. Average both orders including the diagonal. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Correction
open Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss


/-- Bound both orders of correction by the directional variances (sec:directions). -/
lemma pair (q : Fintype.card F = 2^18) (f : FunctionOn F) (s r : F)
    {t : ℝ} (p : 0 ≤ t)
    (u : err f r ≤ Plane.cutoff-t) (v : err f s ≤ Plane.cutoff-t) :
    (err (improve f r) s+err (improve f s) r)*t^2 ≤
      lineVar (lossAt f r) s+lineVar (lossAt f s) r := by
  have k := (Pts).mono fun x => plane f s r q x p u v
  rw [Draw.scale',Draw.add,Draw.add,view_gap,view_gap,view_dev,view_dev] at k
  exact k

/-- Exchange the order of a pair of independent draws in the two-term bound (sec:directions). -/
lemma ordered [Fintype I] (p : Draw I) (x y : I → I → ℝ) (k : ℝ)
    (h : ∀ i j, (x i j+x j i)*k ≤ y i j+y j i) :
    p.E (fun i => p.E (x i))*k ≤ p.E (fun i => p.E (y i)) := by
  have i := p.mono fun i => p.mono (h i)
  simp only [p.scale',p.add] at i
  linarith only [i,p.flip p y,
    congrArg (fun z => z*k) (p.flip p x)]

#print axioms pair
#print axioms ordered
end MIPStar.GapFormal.ScalePrice.Correction
