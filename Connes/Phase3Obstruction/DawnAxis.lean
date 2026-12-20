import Connes.Phase3Obstruction.ZephyrResult

/-! A cyclic comparison on the rightmost letter of a section.
Pair n with the inverse of the opposite representative. At most
one of the two paths incurs a full turn. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn
open Crown Crown.Grid AltPort FiveSharp Weighted Accel
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 820000
set_option maxRecDepth 14000
variable {d : ℕ}

theorem stepY (y : UnitaryMatrix d) (X : CMatrix d) (j n : F) :
    hsNorm ((act (y^j.val) (act (y^n.val) X) - act (y^(j+n).val) X) +
      (act (y^j.val) (act (y^(-n).val)⁻¹ X) - act (y^(j+n).val) X)) ≤ disp (y^19) X := by
  rw [←act_mul,←act_mul,←pow_add]
  by_cases hn : n = 0
  · subst n
    simp only [neg_zero,ZMod.val_zero,add_zero,pow_zero,inv_one,mul_one,sub_self,hsNorm_zero]
    exact disp_pos _ _
  have h : (-n).val = 19-n.val := by rw [ZMod.neg_val,if_neg hn]
  have a := n.val_lt
  have b := j.val_lt
  rcases lt_or_ge (j.val+n.val) 19 with t|t
  · rw [ZMod.val_add_of_lt t,sub_self,zero_add,
      show y^j.val*(y^(-n).val)⁻¹ = y^(j.val+n.val)*(y^19)⁻¹ by
        rw [show y^19 = y^(-n).val*y^n.val by rw [←pow_add,show (-n).val+n.val=19 by omega],
          pow_add,mul_inv_rev,←mul_assoc,mul_inv_cancel_right],
      act_mul,←map_sub,act_norm]
    exact (disp_inv _ X).le
  have w : (j+n).val = j.val+n.val-19 := by
    rw [ZMod.val_add,Nat.mod_eq_sub_mod t,Nat.mod_eq_of_lt (by omega)]
  rw [show y^j.val*(y^(-n).val)⁻¹ = y^(j+n).val by
        conv_lhs => rw [show j.val = (j+n).val+(-n).val by omega,pow_add,mul_inv_cancel_right],
    sub_self,add_zero,show j.val+n.val=(j+n).val+19 by omega,pow_add,act_mul,←map_sub,act_norm]
  exact le_rfl

theorem lineY (y : UnitaryMatrix d) (X : CMatrix d) (j : F) :
    hsNorm (act (y^j.val) (cyclic y X) - avg (fun n => act (y^n.val) X)) ≤
      1/2 * disp (y^19) X := by
  have h := hs_avg_le (stepY y X j)
  simp only [avg_add,avg_sub,←act_avg] at h
  have m : avg (fun n : F => act (y^(-n).val)⁻¹ X) =
      avg (fun n : F => act (y^n.val)⁻¹ X) :=
    avg_equiv (Equiv.neg F) (fun n => act (y^n.val)⁻¹ X)
  have w : avg (fun n : F => act (y^(j+n).val) X) =
      avg (fun n : F => act (y^n.val) X) :=
    avg_equiv (Equiv.addLeft j) (fun n => act (y^n.val) X)
  rw [m,w] at h
  rw [show act (y^j.val) (cyclic y X) - avg (fun n : F => act (y^n.val) X) =
      (1/2:ℝ) • ((act (y^j.val) (avg (fun n : F => act (y^n.val) X)) - avg (fun n : F => act (y^n.val) X)) +
        (act (y^j.val) (avg (fun n : F => act (y^n.val)⁻¹ X)) - avg (fun n : F => act (y^n.val) X))) by
      simp only [cyclic,map_add,act_scale]
      module,hs_scale,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

#print axioms lineY
end
end MIPStar.Connes.Phase3Obstruction.Dawn
