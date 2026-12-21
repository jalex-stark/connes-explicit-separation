import Connes.Weighted.Itinerary
import Connes.Weighted.Propagate
import Connes.Weighted.Middle
import Connes.Weighted.Pick

/-! One phase of smoothing and recutting. The same initial norm is
used for each subsequent stage, so that no rank lower bound is needed
during the iteration. -/
namespace MIPStar.Connes.Weighted

open AltPort Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d n k i j m l : ℕ} {a : ℝ} {B : Base d} {P Q : CMatrix d}

theorem hs_triangle (P Q : CMatrix d) : hsNorm Q ≤ hsNorm P + hsNorm (P-Q) := by
  have h := hsNorm_add_le P (Q-P)
  rwa [show P + (Q-P) = Q by abel, hsNorm_sub_comm] at h

end MIPStar.Connes.Weighted
