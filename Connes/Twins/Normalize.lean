module

public import Connes.Twins.Interface
public import Connes.Stack.Final

@[expose] public section
/-! FINITE2 §5. Conversion between the two normalizations of condition
(16) using the actual trace coverage of the stacked partial isometry. -/

namespace MIPStar.Connes.Twins

open ThomGame.Analysis Matrix Stack Cover
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m n h : ℕ} [NeZero d]

set_option exponentiation.threshold 1024

theorem scale_hs (d : ℕ) [NeZero d] [NeZero m] (X : CMatrix m) :
    Real.sqrt d * rectHSNorm d X = Real.sqrt m * hsNorm X := by
  have he := congrArg Real.sqrt (scale_norm d m X)
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (rectHSNorm_nonneg _ _), Real.sqrt_sq (rectHSNorm_nonneg _ _)] at he
  exact he

theorem scale_root (d : ℕ) [NeZero d] [NeZero m] (W : Fin h → UnitaryMatrix m) (X : CMatrix m) :
    Real.sqrt d * Real.sqrt (matrixIntertwiningEnergy d W W X) =
      Real.sqrt m * Real.sqrt (matrixCoordinateEnergy W X) := by
  have he := congrArg Real.sqrt (scale_energy d m W W X)
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)] at he
  exact he

theorem normalize [NeZero m] {W : Fin h → UnitaryMatrix m}
    (hd : Real.sqrt d ≤ 2 * Real.sqrt m) (hs : Smooth d W) : NormalSmooth W := by
  intro X hx
  obtain ⟨Y, hy, hdist, he⟩ := hs X hx
  have hp : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))
  have hn := Real.sqrt_nonneg (d : ℝ)
  refine ⟨Y, hy, ?_, ?_⟩
  · have ht := mul_le_mul_of_nonneg_left hdist hn
    rw [scale_hs, mul_add, mul_left_comm (Real.sqrt d) 1024, scale_root] at ht
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [ht, hd]
  · have ht := mul_le_mul_of_nonneg_left he hn
    rw [scale_root] at ht
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [ht, hd]

theorem normalize_pruned {U : Fin h → UnitaryMatrix d} {C : OverlapCover U n}
    (R : Pruned C m) (hs : Smooth d R.W) : NormalSmooth R.W := by
  letI := R.dim_nonzero
  refine normalize ?_ hs
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith only [dimension_lower R.partial_isometry R.coverage, Nat.cast_nonneg (α := ℝ) d]

#print axioms normalize
#print axioms normalize_pruned

end MIPStar.Connes.Twins
