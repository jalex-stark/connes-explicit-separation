import Connes.Padding.Fixed
import Connes.Bands.Interface
import Connes.TerminalWindow
import Connes.Refine.Recover
import Connes.GyzInterface
import Connes.Direct.Parameters
import Connes.ThermalStep

/-! The distance to an enlarged algebra and the energy of its
compression. The power displacement is charged quadratically. -/
namespace MIPStar.Connes.Spare

open Matrix AltPort Crown Terminal
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} [NeZero m] [NeZero h] {W : Fin h → UnitaryMatrix m}
    {r : Plan} {w : Window}

theorem triangle {N : ℕ} (s : ℕ) (X Y Z : CMatrix N) :
    rectHSNorm s (X-Z) ≤ rectHSNorm s (X-Y) + rectHSNorm s (Y-Z) := by
  simpa only [sub_add_sub_cancel] using rectHSNorm_add_le s (X-Y) (Y-Z)

end
end MIPStar.Connes.Spare
