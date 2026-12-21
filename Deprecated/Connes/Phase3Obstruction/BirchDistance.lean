import Connes.Phase3Obstruction.BirchDistance
import Deprecated.Connes.Phase3Obstruction.EmberResult

/-! Declarations formerly in `Connes.Phase3Obstruction.BirchDistance` that no main theorem uses. -/

/-! The movement estimate for the original nine coordinates.
The refined shear gap and the short central commutators let us pay
for a factor of four on the other side of the squared estimate. -/
namespace MIPStar.Connes.Phase3Obstruction.Birch
open Variance (Bridges)
open Steep (Bound)
open Ray (Regular)
open AltPort Crown Weighted Heat Finset
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
variable {d n s : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem movement (g : Regular B δ) (hd : 2048*δ ≤ tiny s) (v₁ : Shift B.shears (11/30*tiny s))
    (u₁ : Bound B.powers ((5/16*tiny s))) (hn : n = 5600) (X : CMatrix d)
    (hx : matrixOpNorm X ≤ 1) :
    hsNorm (X - B.channel n X)^2 ≤ 1540 * cost B.G X + 114000 * tiny s ^ 2 := by
  have a := distance g hd v₁ u₁ hn X hx 1
  rw [chain_last] at a
  change hsNorm (X-B.channel n X)^2 ≤ (↑(1:ℕ):ℝ) * _ at a
  simpa only [Nat.cast_one,one_mul] using a

end MIPStar.Connes.Phase3Obstruction.Birch
