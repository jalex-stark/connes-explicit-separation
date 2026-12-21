import Connes.Weighted.Phase

/-! Four successive gains from middle coarea. All bounds are finally
renormalized by the norm of the last nonzero projection. -/
namespace MIPStar.Connes.Weighted

open AltPort Crown FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n : ℕ} {B : Base d} {P Q : CMatrix d}

theorem change_scale {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ 2*y) {i j : ℕ} (hij : i < j) :
    budget j x ≤ budget i y := by
  apply (budget_mono j h).trans
  rw [show budget j (2*y) = 2*budget j y by rw [budget,budget]; ring]
  exact budget_scale (m:=1) hy (by norm_num) (by omega)

-- As in CrownFinish, kept local to avoid depending on reconstruction.

end MIPStar.Connes.Weighted
