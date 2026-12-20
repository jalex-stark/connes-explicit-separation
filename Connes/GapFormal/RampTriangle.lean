import Connes.GapFormal.RampNorm

/-! Minkowski for the normalized ramp measure in costscaleprice.tex. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1200000

variable {x y u : ℝ}
open Bill Connes.Dinur.BridgeLift
variable {I : Type}

open Real Finset Signal

namespace Grid
variable (Q : Grid) {f g h : ℝ → ℝ}

/-- Apply the root mean square triangle inequality under normalized quadrature (sec:scaleprice). -/
theorem lift (l : ∀ u, √(h u) ≤ √(f u)+√(g u))
    (p : ∀ u, 0 ≤ f u) (q : ∀ u, 0 ≤ g u) :
    √(Q.normInt h) ≤ √(Q.normInt f) + √(Q.normInt g) := by
  have w (j : Fin Q.n) := div_nonneg (Q.pos j) spos.le
  have e (r : ℝ → ℝ) : Q.normInt r = ∑ j, Q.w j/scale * r (Q.node j) := by
    simp only [normInt,avg,Finset.sum_div,div_mul_eq_mul_div]
  rw [e,e,e]
  apply sum_triangle (fun j => mul_nonneg (w j) (p _))
    (fun j => mul_nonneg (w j) (q _))
  intro j
  rw [sqrt_mul (w j),sqrt_mul (w j),← mul_add,mul_pow,sq_sqrt (w j)]
  exact mul_le_mul_of_nonneg_left (sqrt_le_iff.mp (l _)).2 (w j)

#print axioms lift
end Grid
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
