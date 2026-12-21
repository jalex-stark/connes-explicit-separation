import Connes.Restack.Final
import Deprecated.Connes.CrownReady
import Deprecated.Connes.Twins.Normalize
import Deprecated.Connes.Twins.Blocks
import Deprecated.Connes.Twins.Change

/-! Declarations formerly in `Connes.Restack.Final` that no main theorem uses. -/

/-! FINITE2 §§4–5 with the revised overlap-cover parameters. The
output retains the original trace denominator for the partial isometry
and uses the intrinsic denominator of the stacked tuple for smoothing. -/

namespace MIPStar.Connes.Restack

open AltPort Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}

/-- Reconstruction from the common ready tolerance used for the cover. -/
theorem stack (C : Refine.OverlapCover U n) {b : ℝ} (g : Crown.Ready U b)
    (hb : b ≤ (1/2:ℝ)^240) :
    ∃ m, NeZero m ∧ ∃ (W : Fin (h+h) → UnitaryMatrix m)
      (Y : Matrix (Fin m) (Fin d) ℂ) (P : MatrixScalarGapPartition W ((1/2:ℝ)^70)),
      (∀ i, P.E i ≠ 0) ∧ m ≤ 3*d ∧ Refine.NormalSmooth W ∧
      IsStarProjection (Yᴴ*Y) ∧ matrixTraceReal d (1-Yᴴ*Y) ≤ (1/2:ℝ)^54 ∧
      matrixIntertwiningEnergy d (Fin.append U U) W Y ≤ (1/2:ℝ)^124 :=
  stack_sharp C g (hb.trans (by norm_num))

end MIPStar.Connes.Restack
