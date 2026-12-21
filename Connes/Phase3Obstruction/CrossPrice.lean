import Connes.Phase3Obstruction.Residual

/-!
Control the nonconstant central part from SkewFlat by a positive
linear price at the tested matrix. Only the difference of the two
central exponents contributes.
-/
namespace MIPStar.Connes.Phase3Obstruction.Central
open AltPort Crown Crown.Grid Weighted FiveSharp ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 700000
variable {d : ℕ} {X : CMatrix d}

theorem digitDist (x : UnitaryMatrix d) (X : CMatrix d) (k z : F) :
    hsNorm (act (x^k.val) X - act (x^z.val) X) ≤ 18*disp x X := by
  have m (k z : F) (h : z.val ≤ k.val) :
      hsNorm (act (x^k.val) X - act (x^z.val) X) ≤ 18*disp x X := by
    rw [show k.val = z.val + (k.val-z.val) by omega,pow_add,act_mul,←map_sub,act_norm]
    apply (disp_pow x _ X).trans
    have hv := k.val_lt
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k.val - z.val ≤ 18 by omega))
      (disp_pos _ _)
  rcases le_total z.val k.val with h|h
  · exact m k z h
  · rw [hsNorm_sub_comm]; exact m z k h

end
end MIPStar.Connes.Phase3Obstruction.Central
