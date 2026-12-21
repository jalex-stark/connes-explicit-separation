import Connes.BinaryScore.Score

/-! Exact unnormalized cost for a weighted game and the two branches. -/
namespace MIPStar.Connes.BinaryScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq A]

theorem cost_eq (G : Game X Y A B) (p : Corr X Y A B) (hp : p.IsProb) (ht : G.total ≠ 0) :
    cost G p = G.total * (1-G.winProb p) := by
  rw [cost, mul_sub, mul_one]
  have h : G.total * G.winProb p =
      ∑ x, ∑ y, G.w x y * (∑ a, ∑ b, if G.V x y a b then p x y a b else 0) := by
    simp only [Game.winProb,Game.μ,Finset.mul_sum,← mul_assoc,mul_div_cancel₀ _ ht]
  rw [h]
  change _ = (∑ x, ∑ y, G.w x y) - _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_one_sub]
  congr 1
  rw [eq_sub_iff_add_eq,reject,← hp.sum_eq_one x y,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split <;> simp

variable (G : Game X Y A B) (e : Bool ≃ B)

#print axioms cost_eq
end MIPStar.Connes.BinaryScore
