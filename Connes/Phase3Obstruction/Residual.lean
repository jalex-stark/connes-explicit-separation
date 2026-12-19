import Connes.Phase3Obstruction.AngleMean

/-!
A one-generator estimate. Translating the cyclic mean only costs
one order error. Pair the defects of the original input and the
cyclic mean, using the order estimate only for the second defect.
-/
namespace MIPStar.Connes.Phase3Obstruction.Central
open AltPort Crown Crown.Grid FiveSharp
noncomputable section
set_option maxHeartbeats 750000
variable {d : ℕ}

def positive (x : UnitaryMatrix d) (X : CMatrix d) :=
  avg fun n => act (x ^ n.val) X

theorem shiftPositive (x : UnitaryMatrix d) (X : CMatrix d) (n : F) :
    disp (x^n.val) (positive x X) ≤ disp (x^19) X := by
  rw [positive,disp,act_avg]
  have h := avg_equiv (Equiv.addLeft n) (fun i => act (x ^ i.val) X)
  refine le_trans ?_ (le_refl _)
  conv_lhs => arg 1; rhs; rw [← h]
  apply hs_avg_sub
  intro i
  change hsNorm (act (x^n.val) (act (x^i.val) X) - act (x^(n+i).val) X) ≤ _
  rw [← act_mul,← pow_add]
  rcases lt_or_ge (n.val+i.val) 19 with g|g
  · rw [ZMod.val_add_of_lt g,sub_self,hsNorm_zero]
    exact disp_pos _ _
  · rw [ZMod.val_add_val_of_le g,pow_add,act_mul,← map_sub,act_norm]
    exact le_rfl

theorem shiftMean (x : UnitaryMatrix d) (X : CMatrix d) (n : F) :
    disp (x^n.val) (cyclic x X) ≤ disp (x^19) X := by
  have a := shiftPositive x X n
  have b := shiftPositive x⁻¹ X n
  rw [inv_pow,disp_inv,inv_pow,disp_inv] at b
  have h : cyclic x X = (1/2:ℝ) • (positive x X + positive x⁻¹ X) := by
    simp only [cyclic,positive,inv_pow]
  rw [h,disp,act_scale,map_add,←smul_sub,add_sub_add_comm]
  exact halfsum a b

theorem crossTerm (x : UnitaryMatrix d) (X Y : CMatrix d) {r : ℝ}
    (h : disp x Y ≤ r) :
    (metric d).dot Y (act x X) + (metric d).dot Y (act x⁻¹ X) ≤
      2*(metric d).dot Y X + 1/80*(metric d).dot X (X - act x X) + 40*r^2 := by
  have s := (metric d).square (-(1/80)) (act x X-X) (act x Y-Y)
  rw [half_form,metric_self,(metric d).sub,(metric d).sub' (act x X),(metric d).sub' X (act x Y) Y,
    act_dot,(metric d).flip (act x X) Y,(metric d).flip X (act x Y),
    act_adj,(metric d).flip X Y] at s
  have t := pow_le_pow_left₀ (disp_pos _ _) h 2
  unfold disp at t
  linarith only [t,s]

theorem oneAxis (x : UnitaryMatrix d) (X : CMatrix d) :
    (metric d).dot (loss x X) (loss x X) ≤
      161/160*(metric d).dot X (loss x X) + 20*disp (x^19) X ^ 2 := by
  let Y := cyclic x X
  have h := avg_mono (f:=fun n => (metric d).dot Y (act (x^n.val) X) +
      (metric d).dot Y (act (x^n.val)⁻¹ X))
    (g:=fun n => 2*(metric d).dot Y X +
      1/80*(metric d).dot X (X - act (x^n.val) X) + 40*disp (x^19) X ^ 2)
    (fun n => crossTerm _ _ _ (shiftMean x X n))
  rw [avg_add,avg_add,avg_add,avg_mul (1/80),avg_const,avg_const,←loss_mean] at h
  have hh : (metric d).dot Y (loss x X) =
      (metric d).dot Y X - (1/2) * (avg (fun n => (metric d).dot Y (act (x^n.val) X)) +
      avg (fun n => (metric d).dot Y (act (x^n.val)⁻¹ X))) := by
    rw [loss,cyclic,(metric d).sub',(metric d).scale',(metric d).add',dot_mean_right,dot_mean_right]
  change (metric d).dot (X-Y) (loss x X) ≤ _
  rw [(metric d).sub]
  linarith only [hh,h]

#print axioms oneAxis
end
end MIPStar.Connes.Phase3Obstruction.Central
