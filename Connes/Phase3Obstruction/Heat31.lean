import Connes.Phase3Obstruction.CompactSeries
import Connes.CarryShift
import Connes.Accel.Walk
import Connes.HingeExtract
import Connes.HingeGames
import Connes.Phase3Obstruction.Distance
import Connes.SkewHeat
import Connes.ATCutMass.Channel
import Connes.ATCutMassFit.SixBudget

/-! The nine-step induction revisited with the quadrilateral estimate. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Heat Finset
open Accel (pot pot_start)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {d n s r : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem ninePairing {G : Fin 9 → UnitaryMatrix d} {Φ : CMatrix d →CP CMatrix d}
    (a : Heat.Bound.PotBound G Φ) (X : CMatrix d) :
    (normalizedTrace (star X * (X - Crown.chain Φ 9 X))).re ≤
      2^26 * matrixCoordinateEnergy G X := by
  have k (j : ℕ) : pot X (Crown.chain Φ j X) ≤ j*(4*2^14*216*cost G X) := by
    induction j with
    | zero =>
      change pot X X ≤ _
      rw [pot_start,Nat.cast_zero,zero_mul]
    | succ j ih =>
      rw [chain_last,Nat.cast_succ,add_mul,one_mul]
      exact (a _ _).trans (add_le_add ih le_rfl)
  have hk := k 9
  rw [Nat.cast_ofNat] at hk
  rw [← cost_egy]
  apply Thermal.pairing
  linarith only [hk,cost_pos G X]

open Accel (Global)

end MIPStar.Connes.Phase3Obstruction
