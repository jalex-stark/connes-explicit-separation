import Connes.Block.Expectation
import Deprecated.Connes.AltStatement

/-! Declarations formerly in `Connes.Block.Expectation` that no main theorem uses. -/

/-! The real trace projection and its two contraction properties, NORMALIZATION.md §6.1.
The negative-part proof uses the same test as the GYZ supplement
(ThomGame/Analysis/MatrixConditionalExpectation.lean), over the real trace pairing. -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} (A : Alg d)

variable [NeZero d]

attribute [local instance] MIPStar.Connes.Block.hasProj

theorem E_symm (x y : M d) : ip (E A x) y = ip x (E A y) := by
  rw [← E_pair A (E_mem A x), ip_comm, E_pair A (E_mem A y), ip_comm]

end
end MIPStar.Connes.Block
