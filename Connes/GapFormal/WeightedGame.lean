import Connes.GapFormal.WeightedLaw

/-! PRODUCT_CODE.md §4, correl.tex lem:correlated. Scale the gap by the original
branch weight without changing the strategy for perfect commuting play. -/
noncomputable section
namespace MIPStar.GapFormal.Law
open Finset
set_option maxHeartbeats 1000000

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) (r : Set.Icc (0:ℝ) 1)

/-- The score on the old law ignores the automatically accepted pairs (PRODUCT_CODE.md §4). -/
lemma original (p : Corr X Y A B) : avg G (score (half G) p) = G.winProb p := by
  change avg G _ = avg G (score G p)
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : G.μ x y = 0
  · simp only [h,zero_mul]
  rw [same G x y h]

/-- Recover the independent part of the score from the equal mixture of PRODUCT_CODE.md §2. -/
lemma weighted_success (ht : G.total ≠ 0) (p : Corr X Y A B) :
    (weighted G r).winProb p =
      r.val*G.winProb p + (1-r.val)*(2*(half G).winProb p - G.winProb p) := by
  change avg (weighted G r) (score (half G) p) =
    r.val*G.winProb p + (1-r.val)*(2*avg (half G) (score (half G) p) - G.winProb p)
  rw [weighted_split G r ht,split G ht,original]
  ring

/-- The finite gap after mixing is at least the original gap times its weight
(PRODUCT_CODE.md §4). -/
theorem weighted_finite {δ : ℝ} (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-δ) :
    (weighted G r).qValue ≤ 1-r.val*δ := by
  have lo := mul_le_mul_of_nonneg_left (G.qValue_nonneg.trans hq) r.2.1
  refine Game.qValue_le _ (by linarith only [lo,r.2.2]) ?_
  intro ι κ _ _ _ _ S
  rw [weighted_success G r ht]
  have a := mul_le_mul_of_nonneg_left ((G.le_qValue S).trans hq) r.2.1
  have b := mul_le_mul_of_nonneg_left (upper G ht S.corr_isProb) (sub_nonneg.mpr r.2.2)
  linarith only [a,b]

/-- One commuting strategy wins on both branches of the mixture (PRODUCT_CODE.md §4). -/
theorem weighted_perfect [Nonempty A] [Nonempty B] (h : G.coValue = 1) :
    (weighted G r).coValue = 1 := by
  obtain ⟨H,_,_,_,S,k⟩ := G.coValue_attained
  have ht := Connes.Amplify.nonzero_of_perfect G h
  have t := transfer G ht S.corr_isProb (k.trans h)
  have u : (weighted G r).winProb S.corr = 1 := by
    rw [weighted_success G r ht,t,k,h]
    ring
  exact le_antisymm (weighted G r).coValue_le_one
    (u.symm.le.trans ((weighted G r).le_coValue S))

#print axioms weighted_success
#print axioms weighted_finite
#print axioms weighted_perfect
end MIPStar.GapFormal.Law
