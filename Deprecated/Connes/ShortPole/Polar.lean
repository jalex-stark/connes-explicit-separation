import Connes.ShortPole.Polar
import Deprecated.Connes.QuickMatch.Pooled

/-! Declarations formerly in `Connes.ShortPole.Polar` that no main theorem uses. -/

/-!
# Sharp polar links

The polar completion is the minimum-rank completion of Gao–Yu–Zhi.
Its missing mass and squared error together have a single budget.
Positivity of the shorter operator bounds the energy without a
triangle inequality on the two Dirichlet norms.
-/
namespace MIPStar.Connes.ShortPole

open AltPort Bands
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

variable {t : Frame m I} {i j : I} {X U : CMatrix m} {b r : ℝ}

theorem Link.other (u : Link t i j r) : hsNorm u.U^2 ≤ mass (t.E i) := by
  rw [← gram,exchange]
  exact mass_mono u.final

end
end MIPStar.Connes.ShortPole
