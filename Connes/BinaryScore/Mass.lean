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

theorem mass (f : X × A → (Y ⊕ X × A) → ℝ) :
    (∑ x, ∑ y, (verifier G e).w x y * f x y) =
      ∑ x, ∑ y, G.w x y * (4 * (∑ i, f (x,i) (.inl y)) +
        5 * ∑ i, ∑ j, f (x,i) (.inr (x,j))) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have fe (i : A) : (∑ z : X × A, (verifier G e).w (x,i) (.inr z) * f (x,i) (.inr z)) =
      5 * (∑ y, G.w x y) * ∑ j, f (x,i) (.inr (x,j)) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp [verifier,Finset.mul_sum]
    · intro z _ h
      simp [verifier,Ne.symm h]
    · simp
  simp only [Fintype.sum_sum_type, fe, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    simp only [verifier,Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
  · rw [← Finset.mul_sum,← Finset.sum_mul]
    ring

theorem total (ha : Fintype.card A = 3) : (verifier G e).total = 57*G.total := by
  have h := mass G e (fun _ _ => 1)
  norm_num [ha,Game.total] at h ⊢
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

#print axioms cost_eq
#print axioms mass
#print axioms total
end MIPStar.Connes.BinaryScore
