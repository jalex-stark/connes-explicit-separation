import Connes.Phase3Obstruction.Quad
import Connes.Phase3Obstruction.Distance
import Connes.Phase3Obstruction.Start
import Connes.Phase3Obstruction.Pump

/-!
A one-sided version of HeatPolar. The final defect paired against
the unshifted output is nonnegative by Thermal.firm_power.
Keep only the length of the shifted output.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Heat Weighted Hinge
variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {X : CMatrix d}

private theorem actionSquare (x : UnitaryMatrix d) (X : CMatrix d) :
    disp x X ^ 2 = 2*((metric d).dot X X - (metric d).dot (act x X) X) := by
  rw [disp,← metric_self,Form.sub,Form.sub',Form.sub',act_dot,
    (metric d).flip X (act x X)]
  ring

theorem oneSided [NeZero d] [NeZero h] (x : UnitaryMatrix d) :
    let Y := heat U n X
    disp x Y ^ 2 ≤ disp x X ^ 2 + 2 * disp x X * length U n X +
      2*length U n X*length U n (act x⁻¹ Y) := by
  let Y := heat U n X
  let Q := act x⁻¹ Y
  have l := Heat.cs U n X Q
  have m := (dot_cs (act x X-X) (X-Y)).trans
    (mul_le_mul_of_nonneg_left (dist U n X) (hsNorm_nonneg _))
  have f : (metric d).dot Y Y ≤ (metric d).dot X Y := by
    rw [metric_self]
    exact Thermal.firm_power U n X
  rw [Form.sub,Form.sub',Form.sub'] at m
  rw [Form.sub] at l
  change disp x Y ^ 2 ≤ disp x X ^ 2 + 2*disp x X*length U n X +
    2*length U n X*length U n Q
  rw [actionSquare,actionSquare,act_adj x Y Y]
  rw [act_adj x X Y] at m
  change _ ≤ disp x X * length U n X at m
  change (metric d).dot X Q - (metric d).dot Y Q ≤ _ at l
  linarith only [l,m,f]

#print axioms oneSided
end MIPStar.Connes.Phase3Obstruction
