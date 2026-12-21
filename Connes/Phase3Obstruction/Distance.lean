import Connes.HeatTightChannels

/-!
Measure the full path against the *initial* matrix X. A heat power
increases squared distance to X by at most its defect form on X.
This follows from firmness and the positivity of that form at Y-X.
In particular no energy estimate on the intervening matrices is needed.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Heat
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {d h n s : ℕ} [NeZero d] [NeZero h] {B : Six d} {δ : ℝ}

theorem distanceHeat (U : Fin h → UnitaryMatrix d) (n : ℕ) (X Y : CMatrix d) :
    hsNorm (X - heat U n Y)^2 ≤ hsNorm (X-Y)^2 + length U n X ^ 2 := by
  let Q := Heat.step U n
  have v := Q.pos (Y-X)
  rw [Q.sub,Q.sub',Q.sub',Q.flip X Y] at v
  change 0 ≤ ((metric d).dot (Y - heat U n Y) Y - (metric d).dot (Y - heat U n Y) X)
      - ((metric d).dot (Y - heat U n Y) X - (metric d).dot (X - heat U n X) X) at v
  simp only [Form.sub,metric_self] at v
  rw [length_sq,← metric_self (X - heat U n Y),← metric_self (X-Y)]
  simp only [Form.sub,Form.sub']
  simp only [metric_self]
  rw [(metric d).flip X (heat U n Y), (metric d).flip X Y]
  have t := Thermal.firm_power U n Y
  rw [(metric d).flip] at t
  linarith only [v,t]

theorem distanceRotate (u : UnitaryMatrix d) (X Y : CMatrix d) :
    hsNorm (X - rotateMap u Y)^2 ≤ hsNorm (X-Y)^2 + disp u X^2 / 2 := by
  have t := Accel.pot_rotate u ((1/2:ℝ) • X) Y
  rw [Accel.pot,Accel.pot,Form.scale',Form.scale',disp,act_scale,
    ← smul_sub,hs_scale,hs_scale,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at t
  rw [← metric_self (X - rotateMap u Y),← metric_self (X-Y)]
  simp only [Form.sub,Form.sub']
  simp only [metric_self]
  rw [(metric d).flip X (rotateMap u Y),(metric d).flip X Y,disp]
  linarith only [t]

open Crown.Grid Finset

end MIPStar.Connes.Phase3Obstruction
