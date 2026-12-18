module

public import scratch.connes.Cover.Parameters

/-! Numerical bounds for selection, orthogonal tests and high cuts.
The trajectory precision is distinct from the initial channel tolerance. -/

@[expose] public section
namespace MIPStar.Connes.Refine

open Cover

noncomputable section

def rad : ℝ := (1/2)^59
def stop : ℝ := (1/2)^75
def weight : ℝ := stop^2
def width : ℝ := (1/2)^40
def accuracy : ℝ := (1/2)^344
def tolerance : ℝ := (1/2)^475
def budget : ℝ := (1/2)^375
def varBound : ℝ := (1/2)^163

end

set_option exponentiation.threshold 2048

theorem rad_pos : 0 < rad := by norm_num [rad]
theorem stop_pos : 0 < stop := by norm_num [stop]
theorem weight_pos : 0 < weight := sq_pos_of_pos stop_pos
theorem width_pos : 0 < width := by norm_num [width]
theorem accuracy_pos : 0 < accuracy := by norm_num [accuracy]
theorem tolerance_pos : 0 < tolerance := by norm_num [tolerance]
theorem budget_pos : 0 < budget := by norm_num [budget]
theorem edge_pos : 0 < 1 - 2 * width := by norm_num [width]
theorem first_level : 0 < 2 * rad := mul_pos (by norm_num) rad_pos
theorem gap_inverse : (Real.sqrt kappa)⁻¹ = 1024 := by
  rw [show kappa = ((1/2:ℝ)^10)^2 by norm_num [kappa], Real.sqrt_sq (by positivity)]
  norm_num

theorem terminal_budget' : (1 + 61440 / (kappa * Real.sqrt kappa)) * stop ≤ 1 := by
  rw [show kappa = ((1/2:ℝ)^10)^2 by norm_num [kappa], Real.sqrt_sq (by positivity)]
  norm_num [stop]

theorem exceptional_budget :
    kappa * ((1/2:ℝ)^520)^2 / accuracy + 36 * ((1/2:ℝ)^520)^2 / accuracy^2 ≤ accuracy := by
  norm_num [kappa, accuracy]

theorem variance_budget :
    (2*1024^2 * (40/weight * (9*accuracy)) + 2*tolerance^2) +
      2 * ((1024+1) * tolerance) ≤ varBound := by
  norm_num [weight, stop, accuracy, tolerance, varBound]

theorem spectral_budget :
    Real.sqrt ((8/3 / (2*(1-2*width))) * ((2*rad)⁻¹ * tolerance)^2) / width ≤ budget := by
  apply (div_le_iff₀ width_pos).mpr
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg budget_pos.le width_pos.le,
    by norm_num [width, rad, tolerance, budget]⟩

theorem coverage_budget :
    2 * rad + (2 * rad * (8/3) + 2 * Real.sqrt (8/3) * Real.sqrt (2 * varBound / width)
      + budget) ≤ 9 * rad := by
  have h1 : Real.sqrt (8 / 3) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h2 : Real.sqrt (2 * varBound / width) ≤ (1/2)^61 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by norm_num [varBound, width]⟩
  have h3 := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by norm_num)
  unfold rad budget
  linarith only [h3]

theorem deletion_budget : 2 * budget + 2 * budget ≤ (1/2:ℝ)^373 := by norm_num [budget]

end MIPStar.Connes.Refine
