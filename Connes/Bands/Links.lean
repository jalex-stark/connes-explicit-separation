module

public import Connes.Bands.Interface

@[expose] public section
/-!
# Connecting every block to its class representative

The representative need not have the smallest rank. Apply the
Gao–Yu–Zhi isometry theorem in the direction allowed by the ranks,
then orient the partial isometry from the representative.
-/
namespace MIPStar.Connes.Bands

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} {I : Type} [Fintype I] [DecidableEq I]

theorem mass_pos {P : CMatrix m} (hp : 0 ≤ P) : 0 ≤ mass P :=
  (Complex.nonneg_iff.mp (normalizedTrace_nonneg _ hp)).1

theorem mass_mono {P Q : CMatrix m} (h : P ≤ Q) : mass P ≤ mass Q :=
  normalizedTrace_re_mono h

theorem exchange (X Y : CMatrix m) : mass (X*Y) = mass (Y*X) :=
  congrArg Complex.re (normalizedTrace_mul_comm X Y)

namespace Data
variable [NeZero m]

variable (t : Data m I)

variable {t} {i j : t.S} {r : ℝ}

variable (t)

end Data

end
end MIPStar.Connes.Bands
