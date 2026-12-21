import Connes.Phase3Obstruction.ScaleBound

/-!
The lamp channel has five extra bits of precision. Keep them
when applying the two regularity profiles on the common pad.
-/
namespace MIPStar.Connes.Phase3Obstruction.Scale
open Variance (Bridges baseBridges sixBridges)
open Steep (Bound capAt heatSquared)
open AltPort Crown Weighted Heat Finset
open Accel (pot pot_start)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {d n s r : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

open Accel (Global)

variable {h : ℕ} {U : Fin h → UnitaryMatrix d} {q : ℝ}

omit [NeZero d] in
theorem coarse (h : Bound U q) : Global U q := by
  intro X hx
  rw [Accel.Gap]
  linarith only [h X hx,cost_pos U X]

omit [NeZero d] in
theorem strong (h : FiniteMatrixWeakGap U (1/100) ((4096*δ)^2)) (p : 0 ≤ δ)
    (a : 2^12*δ ≤ q) : Shift U q ∧ Global U q := by
  have t : (4096*δ)^2 ≤ q^2 := pow_le_pow_left₀ (by positivity) (by linarith only [a]) _
  refine ⟨?_,Global.of_weak h (by norm_num) t⟩
  intro X hx
  rw [cost_egy]
  linarith only [h X hx,t]

end MIPStar.Connes.Phase3Obstruction.Scale
