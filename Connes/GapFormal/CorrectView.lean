import Connes.GapFormal.CorrectAlong

/-! costdirections.tex. Directional correction on each translated plane. -/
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

variable (f : FunctionOn F) (x : Point F) (s : F)

/-- The directional correction minimizes error against every legal translated polynomial
(sec:directions). -/
lemma along_opt (g : F → F) (h : Degree 14 g) :
    along (lossAt f s) s x ≤ (Par).E fun u => δ₀ (f (shift x s u)) (g u) := by
  rw [along_loss]
  have a : Degree 1 (fun t => t+(-x 0)) := Degree.identity.add (Degree.const 1 _)
  have k := nearest_line f (name x s) _ (h.compose a)
  rw [← uniform_equiv (Equiv.addLeft (x 0))] at k
  simpa only [Equiv.coe_addLeft,show ∀ u, x 0+u+(-x 0) = u by intro u; abel,run_shift] using k

variable (r : F)
/-- Read a point function on a plane along two chosen directions (sec:directions). -/
def view : Plane.Grid F := fun u v => f (shift (shift x r v) s u)

omit [Fintype F] in
/-- Exchanging the directions transposes the plane (sec:directions). -/
lemma swapped : Plane.rev (view f x s r) = view f x r s := by
  funext u v
  exact congrArg f (other x r u s v)

/-- The chosen directional correction is rowwise nearest on the plane (sec:directions). -/
lemma nearest : Plane.Nearest 14 (view f x s r) (view (improve f s) x s r) := by
  refine ⟨fun y => improve_degree f (shift x r y) s,?_⟩
  intro k hk y
  exact along_opt f (shift x r y) s _ (hk y)

/-- The transverse correction is nearest after swapping the axes (sec:directions). -/
lemma column :
    Plane.Nearest 14 (Plane.rev (view f x s r)) (view (improve f r) x r s) := by
  rw [swapped]
  exact nearest f x r s

#print axioms along_opt
#print axioms nearest
end MIPStar.GapFormal.ScalePrice.Correction
