import Connes.Phase3Obstruction.ArcMoment

/-! Use a free weight to trade the input error against displacement. -/
namespace MIPStar.Connes.Phase3Obstruction.Arc
open AltPort Crown Weighted Accel
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 780000
set_option maxRecDepth 14000
variable {d : ℕ} {F : Chan d} {D : CMatrix d} {x y : UnitaryMatrix d} {e L j : ℝ}

theorem half (h : Mixed F) (D : CMatrix d) : 2*hsNorm (F D - D)^2 ≤ pot D (F D) := by
  let p : Chan d →ₗ[ℝ] ℝ :=
    { toFun := fun G => (metric d).dot (G D) (F D)
      map_add' := by intro U V; rw [LinearMap.add_apply,(metric d).add]
      map_smul' := by intro r G; rw [LinearMap.smul_apply,(metric d).scale]; rfl }
  have b := h p ((hsNorm D^2 + hsNorm (F D)^2)/2) fun u => by
    change (metric d).dot (act u D) (F D) ≤ _
    have a := (metric d).square 1 (act u D) (F D)
    rw [act_dot,metric_self,metric_self] at a
    linarith only [a]
  change (metric d).dot (F D) (F D) ≤ _ at b
  rw [metric_self] at b
  rw [←metric_self,(metric d).sub,(metric d).sub',(metric d).sub',
    metric_self,metric_self,(metric d).flip D (F D),pot]
  linarith only [b]

theorem priced (h : Mixed F) (hd : IsSelfAdjoint D) (hl : pot D (F D) ≤ L)
    (hj : 1 ≤ j) : Fare.RateAt D (F (D^2)) L (1+1/j) (2*j+2) := by
  intro x y e he
  let A := x.val-y.val
  have w := moment h hd x y
  have b := (metric d).square j (A*(F D-D)) (A*D)
  rw [metric_self,metric_self] at b
  have a : hsNorm (A*D)^2 ≤ e^2 := pow_le_pow_left₀ (hsNorm_nonneg _) he 2
  have u : 0 < j := by linarith only [hj]
  apply (mul_le_mul_iff_right₀ u).mp
  rw [mul_add j ((1+1/j)*e^2),← mul_assoc j (1+1/j),mul_add j 1,mul_one,show j * (1 / j) = 1 by field_simp]
  have k : 4*(hsNorm D^2-(metric d).dot (F D) D)+2*hsNorm (F D-D)^2 = 2*pot D (F D) := by
    rw [←metric_self (F D-D),(metric d).sub,(metric d).sub',(metric d).sub',
      metric_self,metric_self,(metric d).flip D (F D),pot]
    ring
  have m := mul_le_mul_of_nonneg_left (half h D) (show 0 ≤ j*(j-1) from
    mul_nonneg u.le (sub_nonneg.mpr hj))
  dsimp only [A] at b a
  dsimp only at w
  linarith only [mul_le_mul_of_nonneg_left w u.le, b,
    mul_le_mul_of_nonneg_left (limit (F D-D) x y) (sq_nonneg j),
    mul_le_mul_of_nonneg_left a (show 0 ≤ j+1 by positivity),
    m, congrArg (fun z : ℝ => j*z) k, mul_le_mul_of_nonneg_left hl
      (show 0 ≤ j*(2*j+2) by positivity)]

#print axioms priced
end
end MIPStar.Connes.Phase3Obstruction.Arc
