import Connes.Lines.Mixing
import Connes.Lines.Test
import Connes.GyzInterface

/-! FINITE2.md §6. A single edge in the intermediate interval yields a clipped
contraction with large overlap. We use the GYZ fourth moment and truncation
lemmas (AltPort.MatrixALTTruncation) with the common singular cutoff 8. -/
namespace MIPStar.Connes.Lines

open AltPort Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {W : Fin h → UnitaryMatrix m}

variable [NeZero m] [NeZero h]

omit [NeZero h] [NeZero m] in
theorem support_norm {B X : CMatrix m} (hb : IsStarProjection B)
    (hr : X * B = X) (hn : matrixOpNorm X ≤ 1) :
    hsNorm X^2 ≤ (normalizedTrace B).re := by
  have h := matrixTraceReal_mono m (matrixContraction_gram_le_support _ _ hb hr hn)
  have h' : (normalizedTrace (star X * X)).re ≤ (normalizedTrace B).re := by
    simpa only [matrixTraceReal,normalizedTrace_re] using h
  rwa [normalizedTrace_gram,Complex.ofReal_re] at h'

end
end MIPStar.Connes.Lines
