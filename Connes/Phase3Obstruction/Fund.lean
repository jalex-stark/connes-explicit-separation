import Connes.Phase3Obstruction.Thin

/-!
Each cycle needs a shear estimate at one starting point, a lamp
estimate at six starting points (two original and four translated),
and the remaining tests only at the start and the end of the shear.
A positive linear functional keeps their charges separate.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 120000
set_option maxRecDepth 12000
noncomputable section

variable {d n k i : ℕ} {X Y : CMatrix d} {q v : ℝ}

abbrev Charge (d : ℕ) := CMatrix d →ₗ[ℝ] ℝ

abbrev Slot := Fin 3 ⊕ Fin 4 ⊕ Fin 2

def shearPrice (B : Base d) : Charge d := (1/2:ℝ) • toll B.shears

def tipTime (n : ℕ) (j : Fin 2) : Fin (n+1) := if j = 0 then 0 else Fin.last n

attribute [local irreducible] lampPrice

variable {B : Base d}

theorem shearPositive (B : Base d) (hp : 0 ≤ X) : 0 ≤ shearPrice B X :=
  mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (toll_pos _ hp)

variable [NeZero d]

end
end MIPStar.Connes.Phase3Obstruction
