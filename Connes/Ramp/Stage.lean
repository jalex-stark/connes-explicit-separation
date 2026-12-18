module

public import Connes.Ramp.Round

/-!
# A chain of high cuts and its pullback

The pullback is linear and positive. Each step maps a test to a
compression of its adjoint image. Test with J²p at every intermediate
stage. This avoids iterating the idempotence cost on expanding families.
-/

@[expose] public section
namespace MIPStar.Connes.Ramp

open ThomGame.Analysis
open Refine (Channel)

open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n j : ℕ} {U : Fin h → UnitaryMatrix d} {β γ ν a e : ℝ}

noncomputable abbrev twice (c : Channel U β) (p : CMatrix d) := c.symm (c.symm p)
noncomputable abbrev defect (c : Channel U β) (p : CMatrix d) :=
  hsNorm (twice c p - c.F (twice c p))

namespace Stage

end Stage

end MIPStar.Connes.Ramp
