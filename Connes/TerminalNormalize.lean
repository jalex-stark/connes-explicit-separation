import Connes.Twins.Normalize
import Connes.TerminalData

/-! TERMINAL §9. Conversion between the two normalizations of condition
(16) using the actual trace coverage of the stacked partial isometry. -/

namespace MIPStar.Connes.Terminal

open AltPort Matrix
open Twins (scale_hs scale_root)
open Stack (dimension_lower)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {r : Plan} {d m n h : ℕ} [NeZero d]

set_option exponentiation.threshold 256

/-- Condition (16) with original normalization, for each contraction separately. -/
def ScaledSmooth (r : Plan) (d : ℕ) (W : Fin h → UnitaryMatrix m) : Prop :=
  ∀ X, matrixOpNorm X ≤ 1 → ∃ Y, matrixOpNorm Y ≤ 1 ∧
    rectHSNorm d (X - Y) ≤ 256 * Real.sqrt (matrixIntertwiningEnergy d W W X) +
      (256*r.e+r.f) ∧
    Real.sqrt (matrixIntertwiningEnergy d W W Y) ≤ r.e+r.f

end MIPStar.Connes.Terminal
