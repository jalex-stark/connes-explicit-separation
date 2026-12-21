import Connes.Phase3Obstruction.AtlasTransfer

/-! Average the affine potential first, following OrientationCost.
Retain symbolic coefficients so different panels can be priced differently. -/
namespace MIPStar.Connes.Phase3Obstruction.Atlas
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y c u : UnitaryMatrix d} {a b v h o : ℝ}

open Finset Hinge
open Oriented (arcSq)
variable {μ δ : ℝ}

def toll (v o μ δ : ℝ) := o+36*v+126*δ+1190*μ

end
end MIPStar.Connes.Phase3Obstruction.Atlas
