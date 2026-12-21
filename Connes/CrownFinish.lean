import Connes.CrownReverse

/-! FINITE2 §8. The cube of the lamp-normalizing rotation is approximately
central for H. The reverse estimate keeps its translate close to A. -/
namespace MIPStar.Connes.Crown

open AltPort ConnesRound ConnesALT ConnesSeven Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {d : ℕ} {A D : StarSubalgebra ℂ (CMatrix d)} {B : Base d}
  {δ β : ℝ}

theorem disp_change (x : UnitaryMatrix d) (X Y : CMatrix d) :
    disp x X ≤ disp x Y + 2*hsNorm (X-Y) := by
  unfold disp
  apply (triangle _ (act x Y) _).trans
  rw [← map_sub, act_norm, two_mul, ← add_assoc, add_comm (hsNorm (_ - Y))]
  have m := triangle (act x Y) Y X
  rw [hsNorm_sub_comm Y X] at m
  linarith only [m]

end
end MIPStar.Connes.Crown
