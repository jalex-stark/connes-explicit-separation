import Connes.Phase3Obstruction.BirchAppend

/-! At 5600 steps the sharper potential from HalfPotential gives
the pairing inequality with the reduced energy. -/
namespace MIPStar.Connes.Phase3Obstruction.Birch
open Crown AltPort Weighted Heat
open Accel (pot pot_rotate pot_start)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d : ℕ} [NeZero d] (B : Six d)
set_option maxHeartbeats 900000

theorem cycle (X Y : CMatrix d) :
    pot X (B.channel 5600 Y) ≤ pot X Y + 2*5601*216*cost B.G X := by
  rw [Six.channel_eq,Six.half]
  have h := SixGap.powers_le B X
  rw [cost_sum] at h
  norm_num at h
  have a := Model.heatCost B.powers X (rotateMap B.r (heat B.shears 5600 Y)) 5600
  have b := Model.heatCost B.shears X Y 5600
  rw [Nat.cast_ofNat] at a b
  linarith only [a,b,pot_rotate B.r X (heat B.shears 5600 Y),h,SixGap.split_cost B X,
    SixGap.shears_le B X,cost_pos B.shears X,sq_nonneg (disp B.r X)]

theorem pairing (X : CMatrix d) :
    (normalizedTrace (star X * (X - Crown.chain (B.channel 5600) 9 X))).re ≤
      2^26 * matrixCoordinateEnergy (append B.G) X := by
  have h (k : ℕ) : pot X (Crown.chain (B.channel 5600) k X) ≤ k*(2*5601*216*cost B.G X) := by
    induction k with
    | zero =>
      change pot X X ≤ _
      rw [pot_start,Nat.cast_zero,zero_mul]
    | succ k ih =>
      rw [chain_last,Nat.cast_succ,add_mul,one_mul]
      exact (cycle B X _).trans (add_le_add ih le_rfl)
  have z := h 9
  rw [Nat.cast_ofNat,cost_append] at z
  rw [←cost_egy]
  apply Thermal.pairing
  linarith only [z,cost_pos (append B.G) X]

#print axioms pairing
end MIPStar.Connes.Phase3Obstruction.Birch
