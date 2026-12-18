module

public import Connes.CapPrice.Both
public import Connes.CapPrice.Pooled
public import Connes.ShortBand.Weighted

@[expose] public section
/-!
# The bill for both orientations of the capped matching

At an edge of defect δ, both orientations have equal testing weight
min(δ,1/32) times the larger vertex mass. Together they pay for
both endpoint prices. Only the matching is chosen using raw defects.
-/
namespace MIPStar.Connes.CapPrice

open Matrix ThomGame.Analysis Crown Terminal Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {W : Fin h → UnitaryMatrix m} {g : ℝ} {w : Window}
open OneMatch (price Edge total)
open QuickMatch (Control)
open Bands (mass)
variable [NeZero m] [NeZero h]

def unitCost (w : Window) := w.rho + 128 * limit w

end
end MIPStar.Connes.CapPrice
