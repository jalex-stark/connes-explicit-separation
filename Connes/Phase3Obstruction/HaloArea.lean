import Connes.Phase3Obstruction.HaloAverage

/-!
Multiple coarea estimates with a common threshold interval.
The bounds add with arbitrary nonnegative coefficients.
-/
namespace MIPStar.Connes.Phase3Obstruction.Halo
open AltPort Crown Weighted MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 750000
set_option maxRecDepth 16000
variable {d h : ℕ} [NeZero h] {B : Base d} {X P : CMatrix d} {r s c : ℝ}

def Budgeted (f : ℝ → ℝ) (w : ℝ) : Prop :=
  IntervalIntegrable f volume (1/10) (99/100) ∧
  (∫ t in (1/10:ℝ)..99/100, shade t * f t) ≤ w

theorem Budgeted.join {f g : ℝ → ℝ} {a b c : ℝ} (x : Budgeted f a) (y : Budgeted g b)
    (hc : 0 ≤ c) : Budgeted (fun t => f t+c*g t) (a+c*b) := by
  refine ⟨x.1.add (y.1.const_mul c),?_⟩
  have l := x.1.continuousOn_mul shadeContinuous.continuousOn
  have w := y.1.continuousOn_mul shadeContinuous.continuousOn
  simp only [mul_add,mul_left_comm (shade _) c]
  rw [intervalIntegral.integral_add l (w.const_mul c),
    intervalIntegral.integral_const_mul c]
  exact add_le_add x.2 (mul_le_mul_of_nonneg_left y.2 hc)

theorem coarea (U : Fin h → UnitaryMatrix d) (hp : IsStarProjection P) (hx : 0 ≤ X)
    (hr : Real.sqrt (cost U X) ≤ r) (hs : 500*r ≤ s) (hm : hsNorm (P-X) ≤ s) :
    Budgeted (fun t => cost U (matrixSpectralCut X t)) (502/1000*r*s) := by
  unfold Budgeted
  simp only [cost_egy]
  rw [hsNorm_sub_comm] at hm
  rw [cost_egy,Real.sqrt_le_iff] at hr
  have hy := hx.isSelfAdjoint.isHermitian
  have h₀ := (hsNorm_nonneg _).trans hm
  have h₁ := hr.1
  have hd : Real.sqrt (hsNorm (X-P)^2/4 * matrixCoordinateEnergy U X) ≤ s/2*r := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,(mul_le_mul (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (hsNorm_nonneg _) hm 2) (by norm_num)) hr.2
      (matrixCoordinateEnergy_nonneg _ _) (by positivity)).trans_eq (by ring)⟩
  refine ⟨matrixSpectralCut_energy_intervalIntegrable hy U _ _,?_⟩
  apply (wideIntegral hy hp U shadeContinuous
    (fun t _ => ⟨min_le_left _ _,
     min_le_right _ _⟩) (by norm_num)).trans
  linarith only [hd,hr.2,mul_le_mul_of_nonneg_left hs hr.1]

theorem one (u : UnitaryMatrix d) (X : CMatrix d) :
    cost (fun _ : Fin 1 => u) X = disp u X^2/4 := by
  have h := cost_sum (fun _ : Fin 1 => u) X
  rw [Fin.sum_univ_one,Nat.cast_one] at h
  linarith only [h]

end MIPStar.Connes.Phase3Obstruction.Halo
