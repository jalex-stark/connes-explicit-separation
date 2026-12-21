import Connes.Twins.Amp
import Connes.Twins.Signs
import Connes.Stack.Column
import Connes.Cover.Interface
import Connes.GyzInterface

/-! FINITE2 §5. The sum of energies over all rectangles is exactly the
energy for the amplified action. Every norm uses the original denominator d. -/

namespace MIPStar.Connes.Twins

open AltPort Matrix Finset Stack Cover
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m n h : ℕ}

noncomputable def liftAction (n : ℕ) (U : Fin h → UnitaryMatrix d)
    (j : Fin h) : unitaryGroup (Index n d) ℂ :=
  matrixBlockUnitary (κ := fun _ : Fin n => Fin d) (fun _ => U j)

theorem block_sub (X Y : Full n d) (i j : Fin n) :
    block (X - Y) i j = block X i j - block Y i j := rfl

theorem block_mul_left (U : Fin h → UnitaryMatrix d) (k : Fin h)
    (X : Full n d) (i j : Fin n) :
    block ((liftAction n U k).val * X) i j = (U k).val * block X i j := by
  ext a b
  simp only [liftAction, matrixBlockUnitary, block, Matrix.mul_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli; simp [Ne.symm hli]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem block_mul_right (U : Fin h → UnitaryMatrix d) (k : Fin h)
    (X : Full n d) (i j : Fin n) :
    block (X * (liftAction n U k).val) i j = block X i j * (U k).val := by
  ext a b
  simp only [liftAction, matrixBlockUnitary, block, Matrix.mul_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hlj; simp [hlj]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem norm_blocks (X : Full n d) :
    rectHSNorm d X ^ 2 = ∑ i, ∑ j, hsNorm (block X i j)^2 := by
  simp only [← rectHSNorm_eq_hsNorm, rectHSNorm_sq, block, Index, Fintype.sum_sigma,
    sum_div]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_comm]

theorem energy_blocks (U : Fin h → UnitaryMatrix d) (X : Full n d) :
    matrixIntertwiningEnergy d (liftAction n U) (liftAction n U) X =
      ∑ i, ∑ j, matrixCoordinateEnergy U (block X i j) := by
  simp only [matrixIntertwiningEnergy, norm_blocks, block_sub, block_mul_left, block_mul_right,
    matrixCoordinateEnergy, ← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [sum_comm]

variable {U : Fin h → UnitaryMatrix d} {C : OverlapCover U n}

#print axioms norm_blocks
#print axioms energy_blocks

end MIPStar.Connes.Twins
