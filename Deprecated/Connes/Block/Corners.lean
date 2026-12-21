import Connes.Block.Corners
import Deprecated.Connes.Block.Resolution

/-! Declarations formerly in `Connes.Block.Corners` that no main theorem uses. -/

/-! Orthogonal corners and operator bounds for the noncommuting partition argument.
All sums below use the normalized trace on the original matrix algebra. -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {A B : Alg d}

namespace Resolution

variable (P : Resolution A)

theorem qP (i : P.I) : q (P.p i) = tr (P.p i) := by rw [q, P.adj, P.idem]

theorem complement (i : P.I) (x : M d) :
    q (x - P.p i*x) + q (P.p i*x) = q x := by
  rw [q_expand, ← ip, ← P.qL]
  ring

end Resolution

end
end MIPStar.Connes.Block
