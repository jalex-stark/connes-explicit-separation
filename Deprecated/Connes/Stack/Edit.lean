import Connes.Stack.Edit

/-! Declarations formerly in `Connes.Stack.Edit` that no main theorem uses. -/

/-! FINITE2 §5, equation (17). A repeated tuple has the same normalized
energy. Editing the outer action costs at most half the mean squared edit
in addition to twice the original intertwining energy. -/

namespace MIPStar.Connes.Stack

open AltPort Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m h : ℕ}

set_option exponentiation.threshold 1024 in
theorem double_edit_energy [NeZero h] (U : Fin h → UnitaryMatrix d)
    (v : Fin h → UnitaryMatrix m) (W : Fin (h + h) → UnitaryMatrix m)
    {Y : Matrix (Fin m) (Fin d) ℂ} (hY : IsStarProjection (Yᴴ * Y))
    (he : matrixIntertwiningEnergy d U v Y ≤ (1 / 2 : ℝ)^357)
    (hs : (∑ j, rectHSNorm d ((W j).val - (Fin.append v v j).val)^2) ≤
      2 * (h : ℝ) * (1 / 2 : ℝ)^658) :
    matrixIntertwiningEnergy d (Fin.append U U) W Y ≤ (1 / 2 : ℝ)^355 := by
  have hs' : (∑ j, rectHSNorm d ((W j).val - (Fin.append v v j).val)^2) ≤
      ((h + h : ℕ) : ℝ) * (1 / 2 : ℝ)^658 := by
    rwa [Nat.cast_add, ← two_mul (h : ℝ)]
  have ht := edit_energy d (Fin.append U U) (Fin.append v v) W hY hs'
  rw [repeat_energy] at ht
  linarith only [he, ht]

#print axioms double_edit_energy

end MIPStar.Connes.Stack
