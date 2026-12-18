module

public import Connes.Twins.Product
public import Connes.Stack.Interface
public import Connes.Stack.Edit

@[expose] public section
/-! FINITE2 §5. Treat the change of tuple as an intertwining problem
with the identity as the map. This preserves the coefficient one on
the square root of the input energy. -/

namespace MIPStar.Connes.Twins

open ThomGame.Analysis Matrix Stack Cover
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m n h : ℕ} {U : Fin h → UnitaryMatrix d} {C : OverlapCover U n}

set_option exponentiation.threshold 1024

theorem change_energy (r : ℕ) (u v : Fin h → UnitaryMatrix m)
    {X : CMatrix m} (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (matrixIntertwiningEnergy r v v X) ≤
      Real.sqrt (matrixIntertwiningEnergy r u u X) +
        2 * Real.sqrt (matrixIntertwiningEnergy r u v 1) := by
  have hn : ‖(1 : CMatrix m)‖ ≤ 1 := matrixOpNorm_one_le
  have he := energy_sandwich r u v hn (show ‖X‖ ≤ 1 from hx)
  simpa only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using he

theorem edit_root [NeZero h] (R : Pruned C m) :
    Real.sqrt (matrixIntertwiningEnergy d (Fin.append R.v R.v) R.W 1) ≤ (1 / 2 : ℝ)^330 := by
  have he : (∑ j, rectHSNorm d ((R.W j).val - (Fin.append R.v R.v j).val)^2) ≤
      ((h + h : ℕ) : ℝ) * (1 / 2 : ℝ)^658 := by
    rw [Nat.cast_add, ← two_mul (h : ℝ)]
    exact R.edit
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp only [matrixIntertwiningEnergy, Matrix.mul_one, Matrix.one_mul]
  refine (mul_le_mul_of_nonneg_left he (lazyMarkovWeight_nonneg _)).trans ?_
  rw [← mul_assoc, lazyMarkovWeight_mul_card]
  norm_num

/-- Both directions are needed, before and after applying the channel. -/
theorem edit_transfer [NeZero h] (R : Pruned C m) (X : CMatrix m) (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (matrixIntertwiningEnergy d R.v R.v X) ≤
      Real.sqrt (matrixIntertwiningEnergy d R.W R.W X) + (1 / 2 : ℝ)^329 ∧
    Real.sqrt (matrixIntertwiningEnergy d R.W R.W X) ≤
      Real.sqrt (matrixIntertwiningEnergy d R.v R.v X) + (1 / 2 : ℝ)^329 := by
  have hi := energy_adjoint d (Fin.append R.v R.v) R.W (1 : CMatrix m)
  rw [conjTranspose_one] at hi
  have hf := change_energy d R.W (Fin.append R.v R.v) hx
  have hb := change_energy d (Fin.append R.v R.v) R.W hx
  rw [repeat_energy, hi] at hf
  rw [repeat_energy] at hb
  constructor
  · linarith only [hf, edit_root R]
  · linarith only [hb, edit_root R]

#print axioms edit_root
#print axioms edit_transfer

end MIPStar.Connes.Twins
