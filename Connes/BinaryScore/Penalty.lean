import Connes.BinaryScore.Geometry
import Connes.BinaryScore.Score

/-! Commuting-operator upper bound for the event checks. -/
namespace MIPStar.Connes.BinaryScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem contraction (T : H →L[ℂ] H) (h : T.IsPositive) (k : (1-T).IsPositive) (v : H) :
    ‖T v‖^2 ≤ dprod v (T v) := by
  have c : Commute T (1-T) := by
    change T*(1-T) = (1-T)*T
    simp [mul_sub,sub_mul]
  have p : (T*(1-T)).IsPositive := by
    rw [← ContinuousLinearMap.nonneg_iff_isPositive] at h k ⊢
    exact Commute.mul_nonneg h k c
  have u := p.re_inner_nonneg_right v
  change 0 ≤ (inner ℂ v (T (v - T v))).re at u
  have i : inner ℂ (T v) (T v) = inner ℂ v (T (T v)) := h.isSymmetric v (T v)
  rw [map_sub, inner_sub_right, ← i, Complex.sub_re] at u
  rw [← dprod_self]
  exact sub_nonneg.mp u

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq A]

variable (S : CoStrategy (X × A) (Y ⊕ X × A) Bool B H) (e : Bool ≃ B)

theorem defect_le_penalty (ha : Fintype.card A = 3) (x : X) :
    ‖S.ψ - ∑ i, S.alice (x,i) true S.ψ‖^2 ≤ 4 * penalty e S.corr x := by
  let u := fun i => S.alice (x,i) true S.ψ
  let v := fun i => S.bob (.inr (x,i)) (e true) S.ψ
  have e₁ : ∀ i, ‖u i‖^2 ≤ dprod (u i) S.ψ := by
    intro i
    rw [dprod_swap]
    refine contraction _ (S.alice_pos _ _) ?_ _
    have h := S.alice_sum (x,i)
    rw [Fintype.sum_bool] at h
    rw [← h, add_sub_cancel_left]
    exact S.alice_pos _ _
  have e₂ : ∀ i, ‖v i‖^2 ≤ dprod S.ψ (v i) := by
    intro i
    refine contraction _ (S.bob_pos _ _) ?_ _
    have h := S.bob_sum (.inr (x,i))
    rw [← e.sum_comp, Fintype.sum_bool] at h
    rw [← h, add_sub_cancel_left]
    exact S.bob_pos _ _
  have h : ∀ i j, yes e S.corr x i j = dprod (u i) (v j) := by
    intro i j
    unfold yes CoStrategy.corr dprod
    exact congrArg Complex.re ((S.alice_pos (x,i) true).isSymmetric S.ψ (v j)).symm
  simp only [penalty, h]
  exact norm_penalty ha S.ψ S.norm_ψ u v e₁ e₂

theorem penalty_nonneg (ha : Fintype.card A = 3) (x : X) :
    0 ≤ penalty e S.corr x := by
  linarith only [sq_nonneg ‖S.ψ - ∑ i, S.alice (x,i) true S.ψ‖, defect_le_penalty S e ha x]

#print axioms contraction
#print axioms defect_le_penalty
#print axioms penalty_nonneg
end MIPStar.Connes.BinaryScore
