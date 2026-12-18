module

public import Connes.TallGap.Control
public import Connes.FoldBack.Plain

@[expose] public section
/-!
# Full half-rank test

Use the support of X rather than the individual spectral levels
of X. The signed comparison on the recovered image supplies a
linear inequality in the variance.
-/
namespace MIPStar.Connes.TallGap

open ThomGame.Analysis
open Refine (Channel)
open FoldBack (plain)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n j : ℕ} {U : Fin h → UnitaryMatrix d} {β γ ν a e D g : ℝ}
variable {c : Channel U β} {s : Aperture.Seed c n γ ν} {X : CMatrix d}

variable (p : Tuned c) (r : HalfStack.Stage s j a e)

theorem low_rank (hj : j ≤ 7) (i : Fin n) (hx : Charge.Test (r.P i) X) :
    (normalizedTrace (matrixRealSupport X)).re ≤ 17/32 * (normalizedTrace (s.Q i)).re := by
  have hq := matrixRealSupport_isStarProjection X
  have he : (matrixRealSupport X).rank ≤ X.rank :=
    matrix_cfc_rank_le hx.1.isSelfAdjoint.isHermitian
      (fun t => if t = 0 then 0 else 1) (by simp)
  have hm := (Refine.half_mass hq (r.proj i) ((Nat.mul_le_mul_left 2 he).trans hx.2.2)).trans
    (r.mass i)
  have hg := mul_le_mul_of_nonneg_right (Ramp.growth_bound hj)
    (Complex.nonneg_iff.mp (normalizedTrace_nonneg _ (s.proj i).nonneg)).1
  linarith only [hm,hg]

end MIPStar.Connes.TallGap
