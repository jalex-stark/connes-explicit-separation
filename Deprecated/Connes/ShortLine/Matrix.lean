import Connes.ShortLine.Matrix
import Deprecated.Connes.ShortLine.Residual
import Deprecated.Connes.ShortPole.Polar

/-! Declarations formerly in `Connes.ShortLine.Matrix` that no main theorem uses. -/

/-!
# Joint rectangular estimate

Use the orthonormal eigenbasis construction of Gao–Yu–Zhi
Analysis/MatrixALTHighSpectralBounds (714041680d5a7125d0f475d63241e433fce65713)
on the short power. All its vectors are also eigenvectors of the long
power. The long approximation uses the short classification.
-/
namespace MIPStar.Connes.ShortLine
open MIPStar.Connes.MatrixSupport
open AltPort ShortPole
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

variable {t : Frame m I} (s : Sweep t) {i j : I} {a r : ℝ} {W : CMatrix m}

theorem Sweep.invariant (i j : I) :
    ∀ X ∈ matrixRectangleSubmodule (t.E i) (t.E j),
      s.L.toLinearMap X ∈ matrixRectangleSubmodule (t.E i) (t.E j) :=
  matrixBimodule_rectangle_invariant (matrixPartitionScalarAlgebra t.E) s.L.toLinearMap
    s.module_map _ _ (matrixPartitionScalarAlgebra_projection_mem t.E i)
    (matrixPartitionScalarAlgebra_projection_mem t.E j)

end
end MIPStar.Connes.ShortLine
