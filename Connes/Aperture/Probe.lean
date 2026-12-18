import Connes.SixRepair.Rate
import Connes.Layered.Exclusion
import Connes.Layered.Dilute
import Connes.Pulse.Family
import Connes.Pulse.Rounding
import Connes.Survey.Candidate
import Connes.FineCut.Coarea
import Connes.Refine.Interface
import Connes.FineCut.Schedule
import Connes.GyzInterface
import Connes.Survey.Marker
import Connes.SmoothCover.Family
import Connes.Cover.Coverage
import Connes.Resolve.Inverse
import Connes.Refine.Variance
import Connes.Refine.Round
import Connes.Refine.Mass
import Connes.Aperture.Compare
import Connes.Refine.Numbers
import Connes.RootCover.Energy

/-! Retained mass, bounded sum and obstruction for each of the
transported tests. The numerical projection estimate is proved in
`Connes.CommonCut.Probe`. -/

namespace MIPStar.Connes.Aperture

open AltPort
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d}
variable [NeZero d] [NeZero h]

/-- The retained test obstruction, with a half-identity deficit. -/
structure Seed (c : Channel U β) (n : ℕ) (γ ν : ℝ) where
  Q : Fin n → CMatrix d
  proj : ∀ i, IsStarProjection (Q i)
  mass : (∑ i, (normalizedTrace (Q i)).re) ≤ 11/4
  bound : (∑ i, Q i) ≤ (9/16 * γ⁻¹) • (1 : CMatrix d)
  variance : (∑ i, c.variance (Q i)) ≤ ν
  coverage : (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - ∑ i, Q i)⁺).re ≤ 15/2*γ
  obstruction : ∀ i (p Y : CMatrix d), IsStarProjection p → p ≠ 0 →
    (normalizedTrace p).re ≤ 17/32 * (normalizedTrace (Q i)).re →
    0 ≤ Y → Y ≤ Q i → (normalizedTrace Y).re ≤ (normalizedTrace p).re →
    21/32 * (normalizedTrace p).re ≤ (normalizedTrace (p * c.symm Y)).re →
    (1/2:ℝ)^76 * (normalizedTrace p).re < matrixCoordinateEnergy U (c.symm Y)

end MIPStar.Connes.Aperture
