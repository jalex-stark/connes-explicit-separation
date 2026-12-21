import Connes.TallGap.Control
import Deprecated.Connes.FoldBack.Plain
import Deprecated.Connes.HalfStack.Stage
import Deprecated.Connes.FaceTest.Distance

/-! Declarations formerly in `Connes.TallGap.Control` that no main theorem uses. -/

/-! Keep the original linear charges for near-idempotence and
smoothed energy, but use the stronger signed estimate for movement. -/
namespace MIPStar.Connes.TallGap

open AltPort Gauge
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n j : ℕ} {U : Fin h → UnitaryMatrix d} {β γ ν a e : ℝ}
variable {c : Channel U β} {X : CMatrix d} {s : Aperture.Seed c n γ ν}

variable (p : Tuned c) (r : HalfStack.Stage s j a e)

noncomputable def travel : CMatrix d →ₗ[ℝ] ℝ :=
  p.q + (2^17:ℝ) • p.w.penalty

theorem travel_apply (X : CMatrix d) : travel p X = p.q X + 2^17*p.w.penalty X := rfl

theorem travel_pos (X : CMatrix d) (hx : 0 ≤ X) : 0 ≤ travel p X :=
  add_nonneg (p.pos X hx) (mul_nonneg (by norm_num) (p.w.penalty_pos X hx))

theorem travel_mass : travel p 1 ≤ 2^57*β^2 := by
  rw [travel_apply]
  linarith only [p.mass,p.w.penalty_mass,sq_nonneg β]

theorem variance [NeZero d] (hx : 0 ≤ X) :
    c.variance X ≤ 73728 * matrixCoordinateEnergy U X +
      (1/64000:ℝ)*hsNorm X^2 + travel p (X*X) := by
  rw [travel_apply]
  linarith only [c.variance_le hx,p.sharp X hx,p.w.idempotence hx,
    sq_nonneg (hsNorm X - 2^17*hsNorm (c.F X-c.F (c.F X))),sq_nonneg (hsNorm X)]

end MIPStar.Connes.TallGap
