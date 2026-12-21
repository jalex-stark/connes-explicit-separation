import Connes.FoldBack.Plain
import Deprecated.Connes.HalfStack.Stage

/-! Declarations formerly in `Connes.FoldBack.Plain` that no main theorem uses. -/

/-!
# Removing the intermediate compressions

The comparison map is J² followed on its input side by the j-fold
trace adjoint. Compare its pairing with that of J². Moving the
adjoints one by one onto the fixed reference J²X charges only its
single forward defect at each step.
-/
namespace MIPStar.Connes.FoldBack

open AltPort Gauge
open Ramp (twice defect)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {X Y : CMatrix d} {U : Fin h → UnitaryMatrix d} {β : ℝ}
variable (c : Channel U β)

theorem plain_pos (j : ℕ) (hx : 0 ≤ X) : 0 ≤ plain c j X := by
  induction j generalizing X with
  | zero => exact c.symm_pos (c.symm_pos hx)
  | succ j ih => exact ih (c.pos' _ hx)

theorem plain_norm (j : ℕ) (hx : IsSelfAdjoint X) : hsNorm (plain c j X) ≤ hsNorm X := by
  induction j generalizing X with
  | zero => exact ((symmetric c).hs ((symmetric c).selfadjoint hx)).trans ((symmetric c).hs hx)
  | succ j ih => exact (ih ((reverse c).selfadjoint hx)).trans ((reverse c).hs hx)

theorem plain_sub (j : ℕ) (X Y : CMatrix d) :
    plain c j (X-Y) = plain c j X - plain c j Y := by
  induction j generalizing X Y with
  | zero => simp only [plain, twice, map_sub]
  | succ j ih => rw [plain,plain,plain,map_sub,ih]

theorem first_pair (hx : 0 ≤ X) :
    hsNorm X^2 - 2*c.variance X ≤ (normalizedTrace (twice c X * X)).re := by
  have hh := sq_nonneg (hsNorm (X-c.symm X))
  rw [hsNorm_sub_sq_selfAdjoint hx.isSelfAdjoint (c.symm_pos hx).isSelfAdjoint] at hh
  rw [← square hx.isSelfAdjoint,Channel.variance,twice,
    normalizedTrace_mul_comm (c.symm (c.symm X)) X,c.symm_flip X (c.symm X)]
  linarith only [hh]

theorem retrieval [NeZero d] (j : ℕ) (hx : 0 ≤ X) :
    hsNorm (X-plain c j X)^2 ≤ 4*c.variance X + 2*j*(defect c X * hsNorm X) := by
  have hu := pow_le_pow_left₀ (hsNorm_nonneg _) (plain_norm c j hx.isSelfAdjoint) 2
  rw [hsNorm_sub_sq,hx.isSelfAdjoint.star_eq]
  linarith only [pairing c (X:=X) j hx,first_pair c hx,hu]

end MIPStar.Connes.FoldBack
