import Connes.ShortBand.Mass
import Deprecated.Connes.ShortBand.Interface

/-! Declarations formerly in `Connes.ShortBand.Mass` that no main theorem uses. -/

/-! Weighted rectangle sums for contractions. -/
namespace MIPStar.Connes.ShortBand.Data
open MIPStar.Connes.MatrixSupport

open AltPort Finset
open Bands (mass mass_pos)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]
variable (t : Data m I) {X : CMatrix m}

theorem cost_pos : 0 ≤ t.budget := by
  linarith only [t.retained_pos,t.loss_pos,t.price]

theorem retained_cost : t.retained ≤ t.budget := by
  linarith only [t.loss_pos,t.price]

end
end MIPStar.Connes.ShortBand.Data
