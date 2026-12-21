import Connes.SixGap.Compare
import Connes.SixPush
import Connes.CrownReach

/-! Relative smoothing on six independent roots. The channel depends
on a,b,c,r,t only. In particular it is independent of the marked lamp. -/
namespace MIPStar.Connes.Weighted.Six

open AltPort Crown SixGap
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d n : ℕ} {s : ℝ} (B : Six d)

def half (n : ℕ) (X : CMatrix d) := rotateMap B.r (heat B.shears n X)

/-- The three maps, in order of application from right to left. -/
def channel (n : ℕ) : CMatrix d →CP CMatrix d :=
  applyAfter (matrixMarkovPowerCP B.powers n)
    (applyAfter (rotateCP B.r) (matrixMarkovPowerCP B.shears n))

theorem channel_eq (n : ℕ) (X : CMatrix d) : B.channel n X = heat B.powers n (B.half n X) :=
  rfl

theorem channel_trace [NeZero d] (n : ℕ) (X : CMatrix d) :
    normalizedTrace (B.channel n X) = normalizedTrace X := by
  rw [channel_eq,heat,matrixLazyMarkov_pow_trace,half,rotate_trace,
    heat,matrixLazyMarkov_pow_trace]

theorem channel_one [NeZero d] (n : ℕ) : B.channel n 1 = 1 := by
  have t : rotateMap B.r 1 = 1 := by
    rw [rotate_eq]
    simp only [act,matrixUnitaryConjugation_one]
    module
  simp only [channel_eq,half,heat,matrixLazyMarkov_pow_one,t]

end
end MIPStar.Connes.Weighted.Six
