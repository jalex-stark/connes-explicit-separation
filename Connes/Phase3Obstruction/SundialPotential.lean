import Connes.Phase3Obstruction.SundialDistance

/-! The potential proof of BirchPot now pays per unit of time
instead of charging the longest cycle at every step. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open Crown AltPort Weighted Heat
open Accel (pot pot_rotate pot_start)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d : ℕ} [NeZero d] (B : Six d)
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

theorem cycle (X Y : CMatrix d) (n : ℕ) :
    pot X (B.channel n Y) ≤ pot X Y + ((n:ℝ)+1)*550*cost B.G X := by
  rw [Six.channel_eq,Six.half]
  have a := Model.heatCost B.powers X (rotateMap B.r (heat B.shears n Y)) n
  have b := Model.heatCost B.shears X Y n
  have v : disp B.r X ^ 2 ≤ 36*cost B.G X := by
    linarith only [SixGap.split_cost B X,cost_pos B.H X,sq_nonneg (disp B.t X),
      sq_nonneg (disp B.u X),sq_nonneg (disp B.v X)]
  have p : (0:ℝ) ≤ n+1 := by positivity
  linarith only [a,b,pot_rotate B.r X (heat B.shears n Y),v,
    mul_le_mul_of_nonneg_left (input B X) p,mul_le_mul_of_nonneg_left (rawPower B X) p,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (cost_pos B.G X)]

theorem pairing (X : CMatrix d) :
    (normalizedTrace (star X * (X - tape B days X))).re ≤
      2^26 * matrixCoordinateEnergy (Birch.append B.G) X := by
  have h (ks : List ℕ) :
      pot X (tape B ks X) ≤ (((ks.map ticks).sum:ℝ)+ks.length)*550*cost B.G X := by
    induction ks with
    | nil =>
      change pot X X ≤ _
      simp [pot_start]
    | cons k ks ih =>
      rw [last,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,Nat.cast_add]
      linarith only [cycle B X (tape B ks X) (ticks k),ih]
  have z := h days
  rw [budget,count,Nat.cast_ofNat,Nat.cast_ofNat,Birch.cost_append] at z
  rw [←cost_egy]
  apply Thermal.pairing
  linarith only [z,cost_pos (Birch.append B.G) X]

#print axioms pairing
end MIPStar.Connes.Phase3Obstruction.Sundial
