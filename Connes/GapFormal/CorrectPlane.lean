import Connes.GapFormal.CorrectView

/-! costdirections.tex. Average the plane comparison over arbitrary translations. -/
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


variable (f : FunctionOn F) (s r : F)

/-- Averaging plane discrepancy over translations recovers directional error (sec:directions). -/
lemma view_gap :
    (Pts).E (fun x => Plane.gap (view f x s r) (view (improve f s) x s r)) = err f s :=
  (along_E (along (lossAt f s) s) r).trans (along_E (lossAt f s) s)

/-- Mean plane deviation is the variance of conditional line errors (sec:directions). -/
lemma view_dev : (Pts).E (fun x =>
    Plane.dev (view f x s r) (view (improve f r) x s r) (err f r)) =
    lineVar (lossAt f r) s :=
  along_E (fun x => (along (lossAt f r) s x - err f r)^2) r

/-- Apply the plane comparison to a pair of directional corrections (sec:directions). -/
lemma plane (q : Fintype.card F = 2^18) (x : Point F) {t : ℝ} (p : 0 ≤ t)
    (u : err f r ≤ Plane.cutoff-t) (v : err f s ≤ Plane.cutoff-t) :
    (Plane.gap (view (improve f r) x s r) (view (improve (improve f r) s) x s r) +
    Plane.gap (view (improve f s) x r s) (view (improve (improve f s) r) x r s))*t^2 ≤
      Plane.dev (view f x s r) (view (improve f r) x s r) (err f r) +
      Plane.dev (view f x r s) (view (improve f s) x r s) (err f s) := by
  have k := Plane.contract q (nearest f x s r) (column f x s r)
    (column (improve f r) x r s) (column (improve f s) x s r) p u v
  simp only [swapped] at k
  exact k

#print axioms view_dev
#print axioms plane
end MIPStar.GapFormal.ScalePrice.Correction
