import Connes.Phase3Obstruction.ModelArcs
import Deprecated.Connes.Phase3Obstruction.ReserveShade

/-! Declarations formerly in `Connes.Phase3Obstruction.ModelArcs` that no main theorem uses. -/

/-!
Averaging the shorter arc. The CarryWalk potential changes have
mean zero in the central digit, separately for each power. Thus
there is no cross term between the walk length and the potential.
-/
namespace MIPStar.Connes.Phase3Obstruction.Model
open AltPort Crown Crown.Grid FiveSharp Weighted Accel Finset
open Skew (account spread)
set_option maxHeartbeats 520000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {x y : UnitaryMatrix d}

def arcX (n : F) : ℝ := 21450 * arc n + 1000
def arcY (n : F) : ℝ := 4590 * arc n + 1000
def sectionCost (n j k : F) : ℝ := arcX n + delta n j k

theorem arcBounds (p : Section D ε x y) (n i j k : F) :
    WeightedNear D (sectionCost n j k*ε) (section19 x y i j k*x^n.val)
        (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D (arcY n*ε) (section19 x y i j k*y^n.val)
        (section19 x y i (j+n) k) ∧
    WeightedNear D (sectionCost n j (k+n*j)*ε) (section19 x y i j k*(x^n.val)⁻¹)
        (section19 x y (i-n) j (k+n*j)) ∧
    WeightedNear D (arcY n*ε) (section19 x y i j k*(y^n.val)⁻¹)
        (section19 x y i (j-n) k) := by
  have u := forward p n i j k
  have a := (forward p n (i-n) j (k+n*j)).1.symm.right (x^n.val)⁻¹
  have b := (forward p n i (j-n) k).2.symm.right (y^n.val)⁻¹
  rw [sub_add_cancel, add_sub_cancel_right, mul_inv_cancel_right, disp_inv] at a
  rw [sub_add_cancel, mul_inv_cancel_right, disp_inv] at b
  unfold sectionCost arcX arcY
  exact ⟨u.1.mono (by linarith only [p.pos]),u.2.mono (by linarith only [p.pos]),
    a.mono (by linarith only [p.pos,disp_digit p.dx n]),
    b.mono (by linarith only [p.pos,disp_digit p.dy n])⟩

end
end MIPStar.Connes.Phase3Obstruction.Model
