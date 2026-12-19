import Connes.Phase3Obstruction.Tangent

/-! Reverse the one-generator estimate of Central.oneAxis.
A small cyclic order error bounds the difference between the
quadratic loss and the squared norm of the loss vector. -/
namespace MIPStar.Connes.Phase3Obstruction.Tangent
open AltPort Crown Crown.Grid FiveSharp Central
noncomputable section
set_option maxHeartbeats 750000
variable {d : ℕ}
theorem crossTerm (x : UnitaryMatrix d) (X Y : CMatrix d) {r : ℝ}
    (h : disp x Y ≤ r) :
    (metric d).dot Y (act x X) + (metric d).dot Y (act x⁻¹ X) ≥
      2*(metric d).dot Y X - 1/80*(metric d).dot X (X - act x X) - 40*r^2 := by
  have s := (metric d).square (1/80) (act x X-X) (act x Y-Y)
  rw [half_form,metric_self,(metric d).sub,(metric d).sub' (act x X),(metric d).sub' X (act x Y) Y,
    act_dot,(metric d).flip (act x X) Y,(metric d).flip X (act x Y),
    act_adj,(metric d).flip X Y] at s
  have t := pow_le_pow_left₀ (disp_pos _ _) h 2
  unfold disp at t
  linarith only [t,s]

theorem oneAxis (x : UnitaryMatrix d) (X : CMatrix d) :
    (metric d).dot (loss x X) (loss x X) ≥
      159/160*(metric d).dot X (loss x X) - 20*disp (x^19) X ^ 2 := by
  let Y := cyclic x X
  have h := avg_mono (g:=fun n => (metric d).dot Y (act (x^n.val) X) +
      (metric d).dot Y (act (x^n.val)⁻¹ X))
    (f:=fun n => 2*(metric d).dot Y X -
      1/80*(metric d).dot X (X - act (x^n.val) X) - 40*disp (x^19) X ^ 2)
    (fun n => crossTerm _ _ _ (shiftMean x X n))
  rw [avg_add,avg_sub,avg_sub,avg_mul (1/80),avg_const,avg_const,←loss_mean] at h
  have hh : (metric d).dot Y (loss x X) =
      (metric d).dot Y X - (1/2) * (avg (fun n => (metric d).dot Y (act (x^n.val) X)) +
      avg (fun n => (metric d).dot Y (act (x^n.val)⁻¹ X))) := by
    rw [loss,cyclic,(metric d).sub',(metric d).scale',(metric d).add',dot_mean_right,dot_mean_right]
  change (metric d).dot (X-Y) (loss x X) ≥ _
  rw [(metric d).sub]
  linarith only [hh,h]

#print axioms oneAxis
end
end MIPStar.Connes.Phase3Obstruction.Tangent
