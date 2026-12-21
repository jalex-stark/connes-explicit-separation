import Connes.CrownIterate
import Connes.CrownSpare
import Connes.CrownTuned

/-! Relative smoothing. The numerical error at 1024 repetitions is
small enough for the existing finite reconstruction theorem. -/
namespace MIPStar.Connes.Crown

open AltPort
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d h : ℕ} [NeZero d] [NeZero h]

theorem inverse_root : (Real.sqrt ((1/2 : ℝ)^20))⁻¹ = 1024 := by
  rw [show (1/2 : ℝ)^20 = (1/1024)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end
end MIPStar.Connes.Crown
