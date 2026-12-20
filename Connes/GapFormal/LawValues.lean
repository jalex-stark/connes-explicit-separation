import Connes.GapFormal.LawSupport

/-! PRODUCT_CODE.md §2. The change in the law costs at most half the original gap. -/
noncomputable section
namespace MIPStar.GapFormal.Law
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y A B U V C D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {G : Game X Y A B} {ρ : ℝ}

variable (G : Game X Y A B)

/-- Bound success under the mixture by the mean of the original success and one (PRODUCT_CODE.md
§2). -/
lemma upper (ht : G.total ≠ 0) {p : Corr X Y A B} (hp : p.IsProb) :
    (half G).winProb p ≤ (G.winProb p + 1)/2 := by
  change avg (half G) (score (half G) p) ≤ _
  rw [split G ht]
  refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num)
  · exact sum_le_sum fun x _ => sum_le_sum fun y _ => by
      by_cases k : G.μ x y = 0
      · simp only [k,zero_mul,le_refl]
      · rw [same G x y k]
        exact le_rfl
  calc
    _ ≤ ∑ x, ∑ y, row G x * col G y :=
      sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_of_le_one_right (mul_nonneg (row_pos G x) (col_pos G y))
          ((half G).winSum_mem hp x y).2
    _ = 1 := by simp only [← mul_sum,col_sum G ht,mul_one,row_sum G ht]

/-- At least half of the finite gap survives the change of law (PRODUCT_CODE.md §2). -/
theorem finite (ht : G.total ≠ 0) {δ : ℝ} (hq : G.qValue ≤ 1-δ) :
    (half G).qValue ≤ 1-δ/2 := by
  refine Game.qValue_le _ (by linarith only [hq,G.qValue_nonneg]) ?_
  intro ι κ _ _ _ _ S
  linarith only [upper G ht S.corr_isProb,G.le_qValue S,hq]

/-- The law change preserves perfect commuting value (PRODUCT_CODE.md §2). -/
theorem perfect [Nonempty A] [Nonempty B] (h : G.coValue = 1) :
    (half G).coValue = 1 := by
  obtain ⟨H,_,_,_,S,k⟩ := G.coValue_attained
  have t := transfer G (Connes.Amplify.nonzero_of_perfect G h) S.corr_isProb (k.trans h)
  exact le_antisymm (half G).coValue_le_one (t.symm.le.trans ((half G).le_coValue S))

#print axioms upper
#print axioms finite
#print axioms perfect
end MIPStar.GapFormal.Law
