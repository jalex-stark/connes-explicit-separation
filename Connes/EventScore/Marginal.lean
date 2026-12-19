import Connes.EventScore.Setup
import Connes.BinaryScore.Penalty

/-! Single-party event probabilities for a commuting strategy. -/
namespace MIPStar.Connes.EventScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open BinaryScore
open scoped ComplexOrder

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {X Y A B : Type} [Fintype A] [Fintype B] (S : CoStrategy X Y A B H)

theorem corr_l (x : X) (y : Y) (a : A) :
    (∑ b, S.corr x y a b) = dprod (S.alice x a S.ψ) S.ψ := by
  have h : ∑ b, S.bob y b S.ψ = S.ψ := by rw [← ContinuousLinearMap.sum_apply,S.bob_sum]; rfl
  rw [dprod_swap]
  simp only [CoStrategy.corr,dprod,← Complex.re_sum,← inner_sum,← map_sum,h]

theorem corr_r (x : X) (y : Y) (b : B) :
    (∑ a, S.corr x y a b) = dprod S.ψ (S.bob y b S.ψ) := by
  simp only [CoStrategy.corr,dprod,← Complex.re_sum,← inner_sum,← ContinuousLinearMap.sum_apply,
    S.alice_sum,ContinuousLinearMap.one_apply]

theorem corr_dot (x : X) (y : Y) (a : A) (b : B) :
    S.corr x y a b = dprod (S.alice x a S.ψ) (S.bob y b S.ψ) :=
  congrArg Complex.re ((S.alice_pos x a).isSymmetric S.ψ (S.bob y b S.ψ)).symm

theorem alice_norm (x : X) (a : A) :
    ‖S.alice x a S.ψ‖^2 ≤ dprod (S.alice x a S.ψ) S.ψ := by
  rw [dprod_swap]
  refine contraction _ (S.alice_pos x a) ?_ _
  rw [← ContinuousLinearMap.nonneg_iff_isPositive,sub_nonneg,← S.alice_sum x]
  exact Finset.single_le_sum (f := S.alice x)
    (fun i _ => (ContinuousLinearMap.nonneg_iff_isPositive _).mpr (S.alice_pos _ _))
    (Finset.mem_univ a)

theorem bob_norm (y : Y) (b : B) :
    ‖S.bob y b S.ψ‖^2 ≤ dprod S.ψ (S.bob y b S.ψ) := by
  refine contraction _ (S.bob_pos y b) ?_ _
  rw [← ContinuousLinearMap.nonneg_iff_isPositive,sub_nonneg,← S.bob_sum y]
  exact Finset.single_le_sum (f := S.bob y)
    (fun i _ => (ContinuousLinearMap.nonneg_iff_isPositive _).mpr (S.bob_pos _ _))
    (Finset.mem_univ b)

#print axioms corr_l
#print axioms corr_r
#print axioms corr_dot
#print axioms alice_norm
#print axioms bob_norm
end MIPStar.Connes.EventScore
