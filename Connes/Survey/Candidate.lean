module

public import Connes.Refine.Variance
public import Connes.FineCut.Coarea
public import Connes.Refine.Interface
public import Connes.FineCut.Schedule
public import Connes.GyzInterface

/-!
# Trace-tested candidates

Use the Gao–Yu–Zhi potential increment at the fixed level 1/512.
The projection must lie in R, have small energy and have at most a
sixteenth of its trace outside the low spectral space. We impose no
operator inclusion between that space and R.
-/

@[expose] public section
namespace MIPStar.Connes.Survey

open ThomGame.Analysis
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {R S p F O : CMatrix d} {β : ℝ}

noncomputable abbrev outside (S : CMatrix d) :=
  1 - matrixClosedLowSpectralCut S (1/512)

theorem outside_proj (S : CMatrix d) : IsStarProjection (outside S) :=
  (matrixClosedLowSpectralCut_isStarProjection _ _).one_sub

structure Candidate (U : Fin h → UnitaryMatrix d) (R S p : CMatrix d) : Prop where
  proj : IsStarProjection p
  nonzero : p ≠ 0
  allowed : p ≤ R
  boundary : matrixCoordinateEnergy U p < (1/2:ℝ)^29 * (normalizedTrace p).re
  leak : (normalizedTrace (outside S * p)).re ≤ 1/16 * (normalizedTrace p).re

def Minimal (U : Fin h → UnitaryMatrix d) (R S p : CMatrix d) : Prop :=
  ∀ q, Candidate U R S q → p.rank ≤ q.rank

theorem product_sq (ho : IsStarProjection O) (hp : IsStarProjection p) :
    hsNorm (O*p)^2 = (normalizedTrace (O*p)).re := by
  have he := congrArg Complex.re (normalizedTrace_gram (O*p))
  rw [StarMul.star_mul,ho.isSelfAdjoint.star_eq,hp.isSelfAdjoint.star_eq,←mul_assoc,
    mul_assoc p O O,ho.isIdempotentElem.eq,normalizedTrace_mul_comm (p*O) p,←mul_assoc,
    hp.isIdempotentElem.eq,normalizedTrace_mul_comm p O,Complex.ofReal_re] at he
  exact he.symm

theorem product_bound (ho : IsStarProjection O)
    (hp : IsStarProjection p) (hf : IsStarProjection F) :
    (normalizedTrace (O*F)).re ≤ 2*(normalizedTrace (O*p)).re + 2*hsNorm (F-p)^2 := by
  rw [← product_sq ho hp,← product_sq ho hf]
  have he := hsNorm_add_sq_le_two (O*p) (O*(F-p))
  rw [show O*p+O*(F-p) = O*F by rw [mul_sub]; abel] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hsNorm_nonneg _) (hsNorm_projection_mul_le ho _) 2) (by norm_num)))

namespace Next

end Next
end MIPStar.Connes.Survey
