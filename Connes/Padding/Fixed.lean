import Connes.MatrixSupport.Rectangles
import Connes.Padding.Distance
import Connes.Padding.Residual
import Connes.CrownMetric

/-! The compression of every contraction of the enlarged algebra is
close to a fixed point in the sense of one application of the heat. -/
namespace MIPStar.Connes.Padding
open MIPStar.Connes.MatrixSupport

open Matrix AltPort Bands Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 700000 in
/-- The same orthogonal complement estimate used for algebras in
Gao–Yu–Zhi's MatrixCornerMarkovDecay, for any complex subspace. -/
theorem orthogonal (S : Submodule ℂ (CMatrix m)) (X B : CMatrix m)
    (hb : X-B ∈ S) : hsNorm (X-matrixSubmoduleTraceProjection S X) ≤ hsNorm B := by
  have he := matrixSubmoduleTraceProjection_eq_self _ _ hb
  rw [map_sub,sub_eq_iff_eq_add] at he
  rw [he,←sub_sub,sub_sub_cancel]
  rw [← finiteMatrixHilbert_norm, ← finiteMatrixHilbert_norm, map_sub,
    matrixSubmoduleTraceProjection_embedding, ← Submodule.starProjection_orthogonal_val]
  exact Submodule.norm_starProjection_apply_le _ _

end
end MIPStar.Connes.Padding
