import Connes.FoldBack.Plain

/-!
# A single variance for the reversed test

With J = FT, positivity of ‖TX−JX‖² controls the loss of the extra
factor J in the pairing by the forward defect on JX. The uncompressed
backward trajectory has norm at most ‖TX‖. Together these two bounds
leave only one variance.
-/
namespace MIPStar.Connes.FreshGap
open AltPort Gauge
open Ramp (twice defect)
open FoldBack (plain pairing)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {β : ℝ}
variable {X : CMatrix d}
variable (c : Channel U β)

noncomputable def middle (X : CMatrix d) := hsNorm (c.symm X-c.F (c.symm X))

theorem t_norm (hx : 0 ≤ X) : hsNorm (c.T X)^2 = (normalizedTrace (X*c.symm X)).re := by
  rw [←square (c.pos' _ hx).isSelfAdjoint,c.symm_apply,c.pairing]

theorem first_pair [NeZero d] (hx : 0 ≤ X) :
    (normalizedTrace (X*c.symm X)).re - 2*(middle c X * hsNorm X) ≤
      (normalizedTrace (twice c X * X)).re := by
  have hz := sq_nonneg (hsNorm (c.T X-c.symm X))
  rw [hsNorm_sub_sq_selfAdjoint (c.pos' _ hx).isSelfAdjoint (c.symm_pos hx).isSelfAdjoint,
    ← c.pairing X (c.T X),←c.pairing X (c.symm X)] at hz
  have hh := (le_abs_self _).trans
    (abs_normalizedTrace_pairing_re_le X (c.symm X-c.F (c.symm X)))
  rw [hx.isSelfAdjoint.star_eq,mul_sub,normalizedTrace_sub,Complex.sub_re] at hh
  rw [twice,normalizedTrace_mul_comm _ X,c.symm_flip X (c.symm X)]
  rw [←c.symm_apply X] at hz
  unfold middle
  linarith only [hz,hh]

end MIPStar.Connes.FreshGap
