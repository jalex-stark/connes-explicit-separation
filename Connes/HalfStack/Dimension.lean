module

public import Connes.HalfStack.Polar
public import Connes.HalfStack.Stage
public import Connes.Stack.Final

@[expose] public section
/-! The trace alone gives only m/d ≥ 1/2−9γ. Testing a fixed
polar cutoff first gives m/d ≥ 1−21γ, which suffices for the
normalization in the aggregate estimate. -/

namespace MIPStar.Connes.HalfStack

open ThomGame.Analysis Matrix Finset
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n m j : ℕ} {U : Fin h → UnitaryMatrix d} {β γ ν a e ε b Y : ℝ}
variable {c : Channel U β} {s : Aperture.Seed c n γ ν}
variable [NeZero d] (r : Stage s j a e)

theorem upper (hj : j ≤ 7) : (∑ i, (r.P i).rank) ≤ 3*d := by
  have he := matrixProjectionSumIndex_card_le_three r.proj
    (by simpa only [normalizedTrace_re,matrixTraceReal] using r.total hj)
  rwa [matrixProjectionSumIndex_card] at he

omit [NeZero d] in
theorem covered (hg : 0 < γ) (hj : j ≤ 7) :
    (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - ∑ i, r.P i : CMatrix d)⁺).re ≤ 9 * γ := by
  have hh : Ramp.missing j ≤ 9 := by
    unfold Ramp.missing
    linarith only [show (j:ℝ) ≤ 7 by exact_mod_cast hj]
  exact r.coverage.trans (mul_le_mul_of_nonneg_right hh hg.le)

theorem lower (hg : 0 < γ) (hc : 21*γ ≤ 1/2) (hj : j ≤ 7)
    (C : Stack.Column U r.P m) : (d:ℝ) ≤ 2*m := by
  have ht := threshold_coverage C.T (show (0:ℝ) < 1/4 by norm_num) le_rfl
  rw [C.gram] at ht
  have hl : matrixTraceReal d (1 - (matrixThresholdPolar C.T (1/4))ᴴ *
      matrixThresholdPolar C.T (1/4)) ≤ 1/2 := by
    linarith only [ht,covered r hg hj,hc,hg]
  have hd := Stack.dimension_lower
    (matrixThresholdPolar_partialIsometry C.T (show (0:ℝ) < 1/4 by norm_num)) hl
  linarith only [hd]

end MIPStar.Connes.HalfStack
