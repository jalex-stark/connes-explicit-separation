module

public import Connes.Stack.Column

@[expose] public section
/-! FINITE2 §5. Converting between trace normalized by d and by m. Multiplying
the energy by its denominator removes the normalization. -/

namespace MIPStar.Connes.Stack

open ThomGame.Analysis Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m n h : ℕ}

theorem scale_norm (r s : ℕ) [NeZero r] [NeZero s]
    (X : Matrix (Fin m) (Fin d) ℂ) :
    (r : ℝ) * rectHSNorm r X ^ 2 = (s : ℝ) * rectHSNorm s X ^ 2 := by
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  rw [rectHSNorm_sq, rectHSNorm_sq, mul_div_cancel₀ _ hr, mul_div_cancel₀ _ hs]

theorem scale_trace (r s : ℕ) [NeZero r] [NeZero s] (X : CMatrix d) :
    (r : ℝ) * matrixTraceReal r X = (s : ℝ) * matrixTraceReal s X := by
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  rw [matrixTraceReal, matrixTraceReal, mul_div_cancel₀ _ hr, mul_div_cancel₀ _ hs]

theorem scale_energy (r s : ℕ) [NeZero r] [NeZero s] (U : Fin h → UnitaryMatrix d)
    (v : Fin h → UnitaryMatrix m) (X : Matrix (Fin m) (Fin d) ℂ) :
    (r : ℝ) * matrixIntertwiningEnergy r U v X =
      (s : ℝ) * matrixIntertwiningEnergy s U v X := by
  unfold matrixIntertwiningEnergy
  rw [mul_left_comm (r : ℝ), mul_left_comm (s : ℝ), mul_sum,
    mul_sum (s := univ) (a := (s : ℝ))]
  exact congrArg (lazyMarkovWeight h * ·) (sum_congr rfl fun j _ => scale_norm r s _)

/-- The signed transport cost with denominator matching the pruning API. -/
noncomputable def error {U : Fin h → UnitaryMatrix d} {Q : Fin n → CMatrix d}
    (B : Column U Q m) (i : Fin n) :=
  4 * matrixIntertwiningEnergy m B.v U (B.J i)

theorem error_sum [NeZero m] [NeZero d] {U : Fin h → UnitaryMatrix d}
    {Q : Fin n → CMatrix d} (B : Column U Q m) {s : ℝ}
    (he : ∑ i, matrixCoordinateEnergy U (Q i) ≤ s) :
    (m : ℝ) * ∑ i, error B i ≤ 4 * d * s := by
  calc
    _ = 4 * ((d : ℝ) * ∑ i, matrixIntertwiningEnergy d B.v U (B.J i)) := by
      rw [mul_sum,
    mul_sum (s := univ) (a := (d : ℝ)), mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [error, mul_left_comm (m : ℝ), scale_energy m d]
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (B.pieces_energy.trans he) (by positivity)

#print axioms scale_energy
#print axioms error_sum

end MIPStar.Connes.Stack
