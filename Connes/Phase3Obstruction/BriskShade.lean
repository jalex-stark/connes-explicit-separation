import Connes.Phase3Obstruction.BriskFees
import Connes.Phase3Obstruction.BriskLamp
import Connes.Phase3Obstruction.BriskReserve

/-!
Keep the initial scale v and the residual scale x separate in the
coarea estimate. If y² = x² + 15/16 v², then 72 v x ≤ 38 y².
This is the only contribution from the first travel term.
-/
namespace MIPStar.Connes.Phase3Obstruction.Brisk
open AltPort Crown Weighted Hinge FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {P Q : CMatrix d}
variable {r k e q l j z f w b m : ℕ}

structure State (B : Base d) (n : ℕ) (P Q : CMatrix d) (r k e q l : ℕ) : Prop where
  proj : IsStarProjection Q
  paid : ∃ v : ℝ, Saved B n k q (budget r (hsNorm P)) v Q ∧
    Real.sqrt (cost B.G Q) ≤ e*v
  near : hsNorm (P-Q) ≤ budget l (hsNorm P)

end MIPStar.Connes.Phase3Obstruction.Brisk
