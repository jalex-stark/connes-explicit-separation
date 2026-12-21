import Connes.Inset.Estimate
import Deprecated.Connes.Orbit.Gradient

/-! Declarations formerly in `Connes.Inset.Estimate` that no main theorem uses. -/

/-!
# A sharper joint second moment

Use both omitted corners in the initial affine test. The zero central
pairing argument then gives M ≤ 4s² + L‖y‖₂. Since ‖y‖₂² ≤ M,
Young's inequality bounds M by (34s² + 9L²)/5.
-/
namespace MIPStar.Connes.Inset

open Matrix Microstate ConnesALT ConnesRound Block AltPort Crown
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d] {A B : Alg d} {Y Z Z' : CMatrix d}
  {v w : UnitaryMatrix d} {δ r m : ℝ}

open WordPush (word reach)
open Terminal (Profile Regular)
variable {h : ℕ} [NeZero h] {G : Fin h → UnitaryMatrix d} {p : Profile}

open Orbit (Support joint transfer midpoint annihilate center)

def moment (p : Profile) (δ r : ℝ) :=
  5*r^2 + (25/16)*(2*δ + (p.distance + tiny 16))^2

end
end MIPStar.Connes.Inset
