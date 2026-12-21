import Connes.Phase3Obstruction.SteepTilt

/-! Adapt the five-coordinate sum of FlexGap. The three flat pairs
have clean commuting witnesses, including the last pair through
the near rotation of order three as in ResiduePairs. -/
namespace MIPStar.Connes.Phase3Obstruction.Steep
open Crown Crown.Grid ConnesSeven AltPort Residue
noncomputable section
set_option maxHeartbeats 1200000
open Skew (diagonal)
open Weighted Finset
variable {d : ℕ} {x y : UnitaryMatrix d} {δ : ℝ}

open Oriented (Flat targets)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def Bound {d h : ℕ} (U : Fin h → UnitaryMatrix d) (q : ℝ) :=
  ∀ X, matrixOpNorm X ≤ 1 → 1/42 * cost U X ≤ hsNorm (X-matrixLazyMarkov U X)^2 + q^2

variable {d : ℕ} [NeZero d] {δ : ℝ}

end
end MIPStar.Connes.Phase3Obstruction.Steep
