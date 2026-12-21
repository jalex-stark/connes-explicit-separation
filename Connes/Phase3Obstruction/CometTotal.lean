import Connes.Phase3Obstruction.CometJoint
import Connes.Phase3Obstruction.CometLength

/-!
Retain the translated pairing from Firm. Apply Cauchy–Schwarz
only to the sum of all four pairings.
-/
namespace MIPStar.Connes.Phase3Obstruction.Comet
open AltPort Crown Heat Weighted Hinge
variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {X : CMatrix d}

private theorem actionSquare (x : UnitaryMatrix d) (X : CMatrix d) :
    disp x X ^ 2 = 2*((metric d).dot X X - (metric d).dot (act x X) X) := by
  rw [disp,← metric_self,Form.sub,Form.sub',Form.sub',act_dot,
    (metric d).flip X (act x X)]
  ring

theorem retain [NeZero d] [NeZero h] (x : UnitaryMatrix d) :
    let Y := heat U n X
    disp x Y ^ 2 ≤ disp x X ^ 2 + 2 * disp x X * length U n X +
      2*(metric d).dot (X-Y) (act x⁻¹ Y) := by
  let Y := heat U n X
  let Q := act x⁻¹ Y
  have m := (dot_cs (act x X-X) (X-Y)).trans
    (mul_le_mul_of_nonneg_left (dist U n X) (hsNorm_nonneg _))
  have f : (metric d).dot Y Y ≤ (metric d).dot X Y := by
    rw [metric_self]
    exact Thermal.firm_power U n X
  rw [Form.sub,Form.sub',Form.sub'] at m

  change disp x Y ^ 2 ≤ disp x X ^ 2 + 2*disp x X*length U n X +
    2*(metric d).dot (X-Y) Q
  rw [actionSquare,actionSquare,act_adj x Y Y]
  rw [act_adj x X Y] at m
  change _ ≤ disp x X * length U n X at m
  rw [Form.sub (metric d) X Y Q]
  linarith only [m,f]

open Variance (Bridges)
open Steep (Bound)
open Finset
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable [NeZero d] {B : Six d} {δ : ℝ} {s : ℕ}

end MIPStar.Connes.Phase3Obstruction.Comet
