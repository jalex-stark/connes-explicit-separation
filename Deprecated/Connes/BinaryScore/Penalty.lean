import Connes.BinaryScore.Penalty
import Deprecated.Connes.BinaryScore.Geometry
import Deprecated.Connes.BinaryScore.Score

/-! Declarations formerly in `Connes.BinaryScore.Penalty` that no main theorem uses. -/

/-! Commuting-operator upper bound for the event checks. -/
namespace MIPStar.Connes.BinaryScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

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

#print axioms defect_le_penalty
#print axioms penalty_nonneg
end MIPStar.Connes.BinaryScore
