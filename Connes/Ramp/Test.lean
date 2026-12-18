module

public import Connes.Ramp.Stage
public import Connes.Refine.Interface
public import Connes.FineCut.Schedule
public import Connes.FineCut.Coarea
public import Connes.GyzInterface
public import Connes.SmoothCover.Family
public import Connes.Cover.Coverage
public import Connes.Resolve.Inverse
public import Connes.Refine.Variance
public import Connes.Refine.Round
public import Connes.Refine.Test
public import Connes.Refine.Scaled

/-!
# A lower bound for the expense of any failed half-rank test

When the transported test has large overlap, Survey supplies an
energy bound directly. In the complementary case use its variance
and the idempotence error on J²p. Apply Young before summing.
-/

@[expose] public section
namespace MIPStar.Connes.Ramp

open ThomGame.Analysis
open Refine (Channel)

open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n j : ℕ} {U : Fin h → UnitaryMatrix d} {β γ ν a e ε : ℝ}

theorem twice_pair (c : Channel U β) (hp : IsStarProjection p) :
    (normalizedTrace p).re - 2*c.variance p ≤ (normalizedTrace (twice c p * p)).re := by
  have hh := sq_nonneg (hsNorm (p-c.symm p))
  rw [hsNorm_sub_sq_selfAdjoint hp.isSelfAdjoint (c.symm_pos hp.nonneg).isSelfAdjoint,
    hp.isIdempotentElem.eq] at hh
  rw [Channel.variance,hp.isIdempotentElem.eq,twice,
    normalizedTrace_mul_comm _ p,c.symm_flip p (c.symm p)]
  linarith only [hh]

theorem young (c : Channel U β) (hp : IsStarProjection p) :
    224*(hsNorm p * defect c p) ≤ 1/8*(normalizedTrace p).re + 2*224^2*defect c p^2 := by
  rw [← hsNorm_projection_sq hp]
  linarith only [sq_nonneg (hsNorm p - 896*defect c p)]

variable [NeZero d]

end MIPStar.Connes.Ramp
