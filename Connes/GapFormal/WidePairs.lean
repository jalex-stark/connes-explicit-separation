import Connes.GapFormal.WideAlong
import Connes.GapFormal.CorrectMinimum

/-! costdirections.tex. Average the plane comparison in each pair of directions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))

/-- Variance of the conditional mean along a raw direction (sec:directions). -/
def lineVar (f : V F → ℝ) (s : V F) := (Pts).E fun x => (along f s x-(Pts).E f)^2

section
variable (f : FunctionOn F) (x s : V F)
variable (r : V F)
/-- Read a raw point function on a translated two-direction grid (sec:directions). -/
def view : Plane.Grid F := fun u v => f (shift (shift x r v) s u)

omit [Fintype F] in
/-- Swapping the directions transposes the grid (sec:directions). -/
lemma swapped : Plane.rev (view f x s r) = view f x r s := by
  funext u v
  exact congrArg f (other x r u s v)

/-- The chosen correction gives a nearest row approximation (sec:directions). -/
lemma nearest : Plane.Nearest 459 (view f x s r) (view (improve f s) x s r) := by
  refine ⟨fun y => improve_degree f (shift x r y) s,?_⟩
  intro k hk y
  exact along_opt f (shift x r y) s _ (hk y)

/-- The other correction gives a nearest column approximation (sec:directions). -/
lemma column :
    Plane.Nearest 459 (Plane.rev (view f x s r)) (view (improve f r) x r s) := by
  rw [swapped]
  exact nearest f x r s

end

variable (f : FunctionOn F) (s r : V F)

/-- Averaging the grid cost gives the directional error (sec:directions). -/
lemma view_gap :
    (Pts).E (fun x => Plane.gap (view f x s r) (view (improve f s) x s r)) = err f s :=
  (along_E (along (lossAt f s) s) r).trans (along_E (lossAt f s) s)

/-- Averaging grid deviations gives the conditional variance (sec:directions). -/
lemma view_dev : (Pts).E (fun x =>
    Plane.dev (view f x s r) (view (improve f r) x s r) (err f r)) =
    lineVar (lossAt f r) s :=
  along_E (fun x => (along (lossAt f r) s x - err f r)^2) r

/-- Apply the raw grid comparison on a translated plane (sec:directions). -/
lemma plane (q : Fintype.card F = 2^18) (x : V F) {t : ℝ} (p : 0 ≤ t)
    (u : err f r ≤ Two.cutoff-t) (v : err f s ≤ Two.cutoff-t) :
    (Plane.gap (view (improve f r) x s r) (view (improve (improve f r) s) x s r) +
    Plane.gap (view (improve f s) x r s) (view (improve (improve f s) r) x r s))*t^2 ≤
      Plane.dev (view f x s r) (view (improve f r) x s r) (err f r) +
      Plane.dev (view f x r s) (view (improve f s) x r s) (err f s) := by
  have k := Two.contract q (nearest f x s r) (column f x s r)
    (column (improve f r) x r s) (column (improve f s) x s r) p u v
  simp only [swapped] at k
  exact k

/-- Bound the sum of both orders of correction by directional variances (sec:directions). -/
lemma pair_bound (q : Fintype.card F = 2^18) (f : FunctionOn F) (s r : V F)
    {t : ℝ} (p : 0 ≤ t)
    (u : err f r ≤ Two.cutoff-t) (v : err f s ≤ Two.cutoff-t) :
    (err (improve f r) s+err (improve f s) r)*t^2 ≤
      lineVar (lossAt f r) s+lineVar (lossAt f s) r := by
  have k := (Pts).mono fun x => plane f s r q x p u v
  rw [Draw.scale',Draw.add,Draw.add,view_gap,view_gap,view_dev,view_dev] at k
  exact k

#print axioms pair_bound
end MIPStar.GapFormal.ScalePrice.Wide
