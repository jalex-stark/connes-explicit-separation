import Connes.ShortBand.Global
import Deprecated.Connes.ShortBand.Mass

/-! Declarations formerly in `Connes.ShortBand.Global` that no main theorem uses. -/

/-!
# Uniform approximation by the compressed matrix entries

The orthogonal projection onto the span is an auxiliary Hilbert
space map. Its image need not be a subalgebra. The coefficients
obey the same vertex estimate as the input.
-/
namespace MIPStar.Connes.ShortBand.Data.Anchor
open MIPStar.Connes.MatrixSupport

open AltPort Finset
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]
variable {t : Data m I} (a : t.Anchor) {X : CMatrix m}

theorem compress_exact (X : CMatrix m) : t.F (t.sub*X*t.sub) = t.sub*t.F X*t.sub := by
  have h : t.sub ∈ matrixPartitionScalarAlgebra t.E :=
    (matrixPartitionScalarAlgebra t.E).sum_mem (fun i _ =>
      matrixPartitionScalarAlgebra_projection_mem t.E i.val)
  exact t.s.module_map _ X _ h h

end
end MIPStar.Connes.ShortBand.Data.Anchor
