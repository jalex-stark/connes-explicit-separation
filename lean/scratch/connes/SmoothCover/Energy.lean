module

public import scratch.connes.SmoothCover.Raw
public import scratch.connes.AltPort.MatrixScalarCornerMass

/-! The energy cost of deleting a subprojection is bounded by the
normalized mass lost. The calculation parallels the pointwise step
in Gao–Yu–Zhi's FiniteUCPHeatBounds. -/

@[expose] public section
namespace MIPStar.Connes.SmoothCover

open AltPort
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} [NeZero d] [NeZero h] {P Q : CMatrix d}

omit [NeZero d] [NeZero h] in
theorem energy_add (U : Fin h → UnitaryMatrix d) (X Y : CMatrix d) :
    matrixCoordinateEnergy U (X + Y) ≤
      2 * matrixCoordinateEnergy U X + 2 * matrixCoordinateEnergy U Y := by
  have he (V : CMatrix d) : V * (X + Y) - (X + Y) * V =
      (V * X - X * V) + (V * Y - Y * V) := by
    rw [mul_add, add_mul]
    abel
  unfold matrixCoordinateEnergy
  rw [mul_left_comm (2 : ℝ) (lazyMarkovWeight h), mul_left_comm (2 : ℝ) (lazyMarkovWeight h),
    ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (lazyMarkovWeight_nonneg h)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [he]
  exact hsNorm_add_sq_le_two _ _

/-- Bound for any subprojection, regardless of how it was chosen. -/
theorem deletion_energy (U : Fin h → UnitaryMatrix d) (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hle : P ≤ Q) :
    matrixCoordinateEnergy U P ≤ 2 * matrixCoordinateEnergy U Q +
      2 * (normalizedTrace (Q - P)).re := by
  have hm := hP.sub_of_mul_eq_left hQ ((projection_le_iff_mul_eq_left hP hQ).mp hle)
  have he := energy_add U Q (P - Q)
  rw [show Q + (P - Q) = P by abel] at he
  refine he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  have hb := matrixCoordinateEnergy_le_hsNorm_sq U (P - Q)
  rw [hsNorm_sub_comm, hsNorm_projection_sq hm] at hb
  exact hb

end MIPStar.Connes.SmoothCover
