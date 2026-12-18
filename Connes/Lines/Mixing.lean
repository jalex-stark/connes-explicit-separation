module

public import Connes.Lines.Powers
public import Connes.GyzInterface

@[expose] public section
/-! FINITE2.md §6. Decay of the scalar mixing error at both power lengths,
using Bernoulli's inequality in blocks of 2^70 steps. -/
namespace MIPStar.Connes.Lines

open ThomGame.Analysis Crown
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

theorem small_decay (n : ℕ) (hn : steps ≤ n) : (1-gap)^n ≤ rho^4 := by
  have hbase : 0 ≤ 1 - gap := sub_nonneg.mpr gap_le
  have hle : 1 - gap ≤ 1 := sub_le_self _ (by norm_num [gap])
  have hk : 2^70 * (252*4) ≤ n := le_trans (by norm_num [steps]) hn
  apply (pow_le_pow_of_le_one hbase hle hk).trans
  rw [pow_mul,rho,← pow_mul (1/2:ℝ)]
  exact pow_le_pow_left₀ (pow_nonneg hbase _) half _

variable {m h : ℕ} [NeZero m] [NeZero h] {W : Fin h → UnitaryMatrix m}
    (P : MatrixScalarGapPartition W gap) (hne : ∀ i, P.E i ≠ 0)

include hne in
theorem mixing (n : ℕ) (hn : steps ≤ n) :
    matrixScalarMixingError P.E (heat W n) ≤ rho^4 :=
  (P.scalarCornerError_le gap_le hne n).trans (small_decay n hn)

include hne in
theorem small_mixing : matrixScalarMixingError P.E (heat W steps) ≤ 1/8 :=
  (mixing P hne steps le_rfl).trans (by norm_num [rho])

/-- The interval to be discarded for the shorter power G. -/
def Bad (i j : Fin P.n) : Prop :=
  ∃ (lam : ℝ) (X : CMatrix m), X ≠ 0 ∧ P.E i * X = X ∧ X * P.E j = X ∧
    heat W steps X = (lam : ℂ) • X ∧ 1/2 < lam ∧ delta < 1 - lam

include hne in
theorem not_bad_diag (i : Fin P.n) : ¬ Bad P i i := by
  rintro ⟨lam,X,hx,hl,hr,he,ha,hb⟩
  rcases matrixScalarMixingError_diagonal_eigenvalue (heat W steps)
    (matrixLazyMarkov_pow_trace W steps) P.E i X hx hl hr lam he with hv|hv
  · linarith only [hb,hv,delta_pos]
  · linarith only [ha,(le_abs_self _).trans (hv.trans (small_mixing P hne))]

#print axioms mixing
#print axioms not_bad_diag

end
end MIPStar.Connes.Lines
