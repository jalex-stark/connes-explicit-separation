module

public import Connes.FreshGap.Bill
public import Connes.SplitGap.Numeric
public import Connes.SplitGap.Retrieval
public import Connes.JointTest.Seed
public import Connes.TallGap.Test

@[expose] public section
/-!
# Full half-rank test

Use the support of X rather than the individual spectral levels
of X. The signed comparison on the recovered image supplies a
linear inequality in the variance.
-/
namespace MIPStar.Connes.SplitGap

open ThomGame.Analysis
open Refine (Channel)
open FreshGap (bill bill_apply middle_sq)
open TallGap (Tuned low_rank probe drift)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n j : ℕ} {U : Fin h → UnitaryMatrix d} {β γ ν a e D g : ℝ}
variable {c : Channel U β} {s : Aperture.Seed c n γ ν} {X : CMatrix d}

variable (p : Tuned c) (r : HalfStack.Stage s j a e)

theorem test [NeZero d] (hj : j ≤ 7) (f : Fits D g) (h : Before c j D r.P r.back)
    (t : JointTest.Repels s) (i : Fin n) (hx : Charge.Test (r.P i) X) (hl : X ≤ r.P i) :
    g * hsNorm X^2 ≤ matrixCoordinateEnergy U X + bill p r i (X*X) := by
  have hY := r.positive i hx.1
  have ht := t i X _ _ (matrixRealSupport_isStarProjection X) (low_rank r hj i hx)
    hx.1.isSelfAdjoint (matrixRealSupport_mul hx.1.isSelfAdjoint.isHermitian)
    hY (r.inside i (hl.trans (r.proj i).le_one)) (FoldBack.back_norm r i hx.1)
  have hh := retrieval c j hx.1 hY (h i X hx.1 hl)
  have he := ht.trans (add_le_add hh
    (mul_le_mul_of_nonneg_left (probe p r i hx.1) (by norm_num)))
  have hj' : (j:ℝ) ≤ 7 := by exact_mod_cast hj
  have h₀ := mul_le_mul_of_nonneg_right hj'
    (mul_nonneg (show 0 ≤ Ramp.defect c X from hsNorm_nonneg _) (hsNorm_nonneg X))
  rw [bill_apply]
  exact combine f (by linarith only [he,h₀]) (c.variance_le hx.1) (p.sharp X hx.1)
    (p.w.idempotence hx.1) (middle_sq p hx.1) (drift p hx.1)

end MIPStar.Connes.SplitGap
