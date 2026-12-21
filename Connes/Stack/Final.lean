import Connes.Stack.Build
import Connes.Stack.Cutoff
import Connes.Stack.Prune
import Connes.Stack.Edit

/-! FINITE2 §§4–5. From an overlap cover to the cut, pruned, doubled
tuple, its scalar-gap partition and the original inclusion maps. -/

namespace MIPStar.Connes.Stack

open AltPort Matrix Cover
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d m n h : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}

set_option exponentiation.threshold 1024

/-- Coverage forces a quantitative lower bound on the stacked dimension. -/
theorem dimension_lower {Y : Matrix (Fin m) (Fin d) ℂ} (hY : IsStarProjection (Yᴴ * Y))
    {s : ℝ} (hc : matrixTraceReal d (1 - Yᴴ * Y) ≤ s) :
    (1 - s) * (d : ℝ) ≤ m := by
  have hone : matrixTraceReal d (1 : CMatrix d) = 1 := by
    rw [matrixTraceReal, ← normalizedTrace_re, normalizedTrace_one, Complex.one_re]
  rw [matrixTraceReal_sub, hone, matrixTraceReal_projection_rank d hY] at hc
  have h₁ : 1 - s ≤ ((Yᴴ * Y).rank : ℝ) / d := by linarith only [hc]
  have h₂ : (Yᴴ * Y).rank ≤ m := by
    simpa only [Fintype.card_fin] using
      (Matrix.rank_mul_le_left Yᴴ Y).trans Yᴴ.rank_le_card_width
  exact ((le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos d))).mp h₁).trans
    (Nat.cast_le.mpr h₂)

#print axioms dimension_lower

end MIPStar.Connes.Stack
