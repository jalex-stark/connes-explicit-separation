import Connes.FocusCorner
import Deprecated.Connes.EnergyPick

/-! Declarations formerly in `Connes.FocusCorner` that no main theorem uses. -/

/-! FOCUS §2. Shifts and selectors on the corner.
Specialized from the square proof by focus_geometry.py. -/
namespace MIPStar.Connes.Square
open Matrix AltPort Win Finset
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k}

namespace Sharp
variable (g : Sharp T ε)

end Sharp

namespace Sharp
variable (g : Sharp T ε)

theorem from_zero (i : I) :
    Step (32*ε) (g.atC 0) (g.atC i) (g.F i) (g.B i) := by
  simpa only [plus_zero] using g.shift_step i 0

end Sharp

variable {i j : I}

namespace Sharp
variable (g : Sharp T ε)

theorem W_keep (i j : I) : Close ε (g.atC i) (g.atC i * g.W i j) := by
  have a := (g.selector i j).lproj ((g.p 0).Eproj i)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,Obs.E, Obs.pick, Obs.at_left,chosen_yes] at a
  simpa only [bit,if_true,one_smul] using a

end Sharp

end
end MIPStar.Connes.Square
