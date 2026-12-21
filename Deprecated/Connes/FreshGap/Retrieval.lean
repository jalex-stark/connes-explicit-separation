import Connes.FreshGap.Retrieval
import Deprecated.Connes.FoldBack.Plain

/-! Declarations formerly in `Connes.FreshGap.Retrieval` that no main theorem uses. -/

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

theorem tight_norm (j : ℕ) (hx : 0 ≤ X) :
    hsNorm (plain c j X) ≤ hsNorm (c.T X) := by
  cases j with
  | zero =>
    rw [plain,twice]
    exact ((symmetric c).hs (c.symm_pos hx).isSelfAdjoint).trans
      ((forward c).hs (c.pos' _ hx).isSelfAdjoint)
  | succ j => exact FoldBack.plain_norm c j (c.pos' _ hx).isSelfAdjoint

theorem retrieval [NeZero d] (j : ℕ) (hx : 0 ≤ X) :
    hsNorm (X-plain c j X)^2 ≤ c.variance X + 4*(middle c X * hsNorm X) +
      2*j*(defect c X * hsNorm X) := by
  have hu := pow_le_pow_left₀ (hsNorm_nonneg _) (tight_norm c j hx) 2
  rw [t_norm c hx] at hu
  rw [hsNorm_sub_sq,hx.isSelfAdjoint.star_eq,Channel.variance,square hx.isSelfAdjoint]
  linarith only [pairing c (X:=X) j hx,first_pair c hx,hu]

end MIPStar.Connes.FreshGap
