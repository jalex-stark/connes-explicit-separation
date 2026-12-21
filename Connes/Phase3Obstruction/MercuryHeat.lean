import Connes.Phase3Obstruction.ScaleTwin

/-!
One preliminary cycle suffices to reduce the input cost in WordPush.
The first movement allowance is 48 times root energy. The later
256-coefficient smoother acts on an input of much smaller energy.
Only inputs from the regular algebra need this strengthened estimate.
-/
namespace MIPStar.Connes.Phase3Obstruction.Mercury
open AltPort Crown Weighted Heat Finset
open Variance (Bridges)
open Steep (Bound)
open Scale (Shift)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {d n s r : ℕ} [NeZero d] {B : Six d} {δ β e : ℝ}

def Prepared (G : Fin 9 → UnitaryMatrix d) (β : ℝ) :=
  ∀ (X : CMatrix d), matrixOpNorm X ≤ 1 → ∀ e : ℝ, 128*tiny 42 ≤ e →
    Real.sqrt (cost G X) ≤ e → ∃ Y, matrixOpNorm Y ≤ 1 ∧
      hsNorm (X-Y) ≤ 50*e + β ∧ ∀ i, disp (G i) Y ≤ 6*β

end MIPStar.Connes.Phase3Obstruction.Mercury
