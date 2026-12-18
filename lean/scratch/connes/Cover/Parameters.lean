module

public import scratch.connes.Cover.Interface

/-! Exact dyadic budgets for FINITE2 §3 through the first part of §5. -/
@[expose] public section
namespace MIPStar.Connes.Cover

noncomputable section
def kappa : ℝ := (1 / 2 : ℝ) ^ 20
def beta : ℝ := (1 / 2 : ℝ) ^ 4550
def alpha : ℝ := (1 / 2 : ℝ) ^ 3000
def gamma : ℝ := (1 / 2 : ℝ) ^ 140
end

theorem kappa_pos : 0 < kappa := by norm_num [kappa]
theorem kappa_le_one : kappa ≤ 1 := by norm_num [kappa]
theorem gamma_pos : 0 < gamma := by norm_num [gamma]
theorem gamma_le_quarter : gamma ≤ 1 / 4 := by norm_num [gamma]
theorem gamma_le_one : gamma ≤ 1 := by norm_num [gamma]
theorem gamma_square_le_one : gamma ^ 2 ≤ 1 := by norm_num [gamma]
theorem gamma_le_kappa : gamma ≤ kappa / 1024 := by norm_num [gamma, kappa]
theorem alpha_pos : 0 < alpha := by unfold alpha; positivity
theorem alpha_le_quarter : alpha ≤ 1 / 4 :=
  le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 2 ≤ 3000 by decide))
    (by norm_num)

theorem alpha_le_gamma_fourth : alpha ≤ gamma ^ 4 := by
  unfold alpha gamma
  rw [← pow_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)

/- The sum of the two excluded traces. We need the squared defect here. -/
set_option exponentiation.threshold 10000 in
theorem discarded_le : kappa * beta ^ 2 / alpha + 36 * beta ^ 2 / alpha ^ 2 ≤ alpha := by
  norm_num [kappa, beta, alpha]

theorem terminal_budget : (1 + 61440 / (kappa * Real.sqrt kappa)) * gamma ≤ 1 := by
  have hs : Real.sqrt kappa = (1 / 2 : ℝ) ^ 10 := by
    rw [show kappa = ((1 / 2 : ℝ) ^ 10) ^ 2 by norm_num [kappa], Real.sqrt_sq (by positivity)]
  rw [hs]
  norm_num [kappa, gamma]

set_option exponentiation.threshold 10000 in
theorem resolvent_budget :
    (9376 / (gamma ^ 2) ^ 4) * (9 * alpha) ≤ (1 / 2 : ℝ) ^ 1862 := by
  norm_num [alpha, gamma]

set_option exponentiation.threshold 10000 in
theorem round_budget {x : ℝ} (hx : x ≤ (1 / 2 : ℝ) ^ 1862) :
    Real.sqrt (x / (2 * gamma)) / gamma ≤ (1 / 2 : ℝ) ^ 721 := by
  apply (div_le_iff₀ gamma_pos).mpr
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num [gamma], ?_⟩
  exact (div_le_div_of_nonneg_right hx (by norm_num [gamma])).trans (by norm_num [gamma])

theorem operator_leakage_budget :
    ((kappa / 512)⁻¹) ^ 2 * gamma = (1 / 2 : ℝ) ^ 82 := by
  norm_num [kappa, gamma]

theorem expansion_budget :
    (1 / 2 : ℝ) ^ 30 ≤ kappa / 512 - 3 * (1 / 2 : ℝ) ^ 82 := by
  norm_num [kappa]

end MIPStar.Connes.Cover
