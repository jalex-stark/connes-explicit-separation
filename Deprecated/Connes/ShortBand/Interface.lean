import Connes.ShortBand.Interface
import Deprecated.Connes.ShortLine.Matrix

/-! Declarations formerly in `Connes.ShortBand.Interface` that no main theorem uses. -/

/-!
# Weighted high classes from two averaging times

Use the shorter channel for the high equivalence relation, and the
longer channel for the actual algebra approximation. Retained and
discarded vertices share a single weighted trace budget.
-/
namespace MIPStar.Connes.ShortBand
open AltPort ShortPole ShortLine Finset
open Bands (mass mass_pos mass_mono exchange gram subtract)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

namespace Data

variable (d : Data m I)

abbrev F := d.s.L
abbrev one := d.s.one
abbrev trace := d.s.trace
abbrev nonzero := d.t.nonzero

end Data

end
end MIPStar.Connes.ShortBand
