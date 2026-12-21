import Connes.Phase3Obstruction.SmallBill
import Deprecated.Connes.Phase3Obstruction.Tip

/-! Declarations formerly in `Connes.Phase3Obstruction.SmallBill` that no main theorem uses. -/

/-!
Refine the estimate in Accel.SharpCharge by summing the individual
displacements. The powers cost their exponent plus the conjugating
letters from Accel.Moves. Also weight the extra translation in
HingePot independently of the full preceding trajectory.
-/
namespace MIPStar.Connes.Phase3Obstruction.Central
open AltPort Crown Crown.Grid ConnesSeven Weighted Accel Hinge Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 820000
variable {d : ℕ} {D : CMatrix d} {ε : ℝ} {B : Base d}

theorem billSmall (u : Raw B D ε) (n : ℕ) : bill B D n ≤ (243*(n:ℝ)+2)*ε^2 := by
  have h := Nat.cast_nonneg (α:=ℝ) n
  unfold bill
  linarith only [mul_le_mul_of_nonneg_left (powerCost u) h,
    mul_le_mul_of_nonneg_left (shearCost u) h,pow_le_pow_left₀ (disp_pos _ _) u.r 2,
    mul_nonneg h (sq_nonneg ε)]

variable {i k n : ℕ} [NeZero d]

theorem probeBudget (hi : i ≤ k) (B : Base d) (D : CMatrix d) (j : Fin 4) (t : Fin (n+1)) :
    pot D (probeAt B n i j t D) ≤
      (101/100*k+1:ℝ)*bill B D n + 202*disp (out B j) D^2 := by
  let X := (Weighted.block B n ^ i) D
  have a := shiftBudget (out B j) D X (((sound_block B n).pow i).hs _)
  have u := (pot_blocks B D n i).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (bill_pos _ _ _))
  have b := pot_track B D (act (out B j) X) (1,t)
  change pot D (probeAt B n i j t D) ≤ pot D (act (out B j) X)+bill B D n at b
  change pot D X ≤ _ at u
  linarith only [u,a,b]

#print axioms probeBudget
#print axioms billSmall
end MIPStar.Connes.Phase3Obstruction.Central
