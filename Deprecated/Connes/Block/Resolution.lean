import Connes.Block.Resolution
import Deprecated.Connes.Block.Expectation

/-! Declarations formerly in `Connes.Block.Resolution` that no main theorem uses. -/

/-! Simultaneous central spectral resolutions, NORMALIZATION.md §6.1.
Only central projection families are required. Common refinements are allowed to
contain zero projections. This avoids choices of labels for empty intersections. -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}

attribute [instance] Resolution.fin

namespace Resolution

variable {A : Alg d} (P : Resolution A)

theorem pos (i : P.I) : 0 ≤ P.p i := by
  have h := (posSemidef_conjTranspose_mul_self (P.p i)).nonneg
  rwa [P.adj, P.idem] at h

end Resolution

end
end MIPStar.Connes.Block
