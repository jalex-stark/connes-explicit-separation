import Connes.Lines.Powers
import Connes.GyzInterface

/-! FINITE2.md §6. Decay of the scalar mixing error at both power lengths,
using Bernoulli's inequality in blocks of 2^70 steps. -/
namespace MIPStar.Connes.Lines

open AltPort Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

theorem gap_le : gap ≤ 1 := by norm_num [gap]

theorem half : (1-gap)^(2^70 : ℕ) ≤ 1/2 := by
  have h₁ : 2 ≤ (1+gap)^(2^70 : ℕ) := by
    apply le_trans _ (one_add_mul_le_pow (by norm_num [gap] : -2 ≤ gap) (2^70))
    norm_num [gap]
  have h₂ : 0 ≤ (1-gap) := sub_nonneg.mpr gap_le
  have h₃ : (1+gap)*(1-gap) ≤ 1 := by linarith only [sq_nonneg gap]
  have h₄ := pow_le_one₀ (mul_nonneg (by norm_num [gap] : 0 ≤ 1+gap) h₂) h₃
    (n := 2^70)
  rw [mul_pow] at h₄
  have h₅ := (mul_le_mul_of_nonneg_right h₁ (pow_nonneg h₂ (2^70))).trans h₄
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by rw [mul_comm]; exact h₅)

variable {m h : ℕ} [NeZero m] [NeZero h] {W : Fin h → UnitaryMatrix m}
    (P : MatrixScalarGapPartition W gap) (hne : ∀ i, P.E i ≠ 0)

end
end MIPStar.Connes.Lines
