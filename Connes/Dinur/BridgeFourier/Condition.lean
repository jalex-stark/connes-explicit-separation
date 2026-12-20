import Connes.Dinur.BridgeFourier.Average

/-! Conditioning any finite seed law on a uniformly distributed leading matrix. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFourier
open Finset
open scoped Classical

/-- The fibers of a finite law over a uniform variable. -/
structure Split (S D : Type) [Fintype S] [Fintype D] where
  law : S → ℝ
  lead : S → D
  nonneg : ∀ s, 0 ≤ law s
  push : ∀ f : D → ℝ, (∑ s, law s * f (lead s)) = mean f

namespace Split
variable {S D R E : Type} [Fintype S] [Fintype D] [Fintype R] [Fintype E]
    (P : Split S D) (Q : Split R E)

def cond (d : D) (s : S) : ℝ :=
  (Fintype.card D : ℝ) * (P.law s * bit (P.lead s = d))

lemma cond_nonneg (d : D) (s : S) : 0 ≤ P.cond d s := by
  exact mul_nonneg (by positivity) (mul_nonneg (P.nonneg s) (by unfold bit; split <;> simp))

lemma cond_support (d : D) (s : S) (h : P.cond d s ≠ 0) :
    P.law s ≠ 0 ∧ P.lead s = d := by
  constructor
  · exact fun hs => h (by simp [cond, hs])
  · by_contra hs
    exact h (by simp [cond, hs])

lemma cond_total [Nonempty D] (d : D) : ∑ s, P.cond d s = 1 := by
  unfold cond
  rw [← mul_sum, P.push (fun x => bit (x = d))]
  simp only [mean, bit, sum_ite_eq', mem_univ, if_true, mul_one]
  exact mul_inv_cancel₀ card_pos.ne'

lemma cond_mean [Nonempty D] (s : S) : mean (fun d => P.cond d s) = P.law s := by
  simp only [mean, cond, ← mul_sum, bit, sum_ite_eq, mem_univ, if_true, mul_one]
  rw [← mul_assoc, inv_mul_cancel₀ card_pos.ne', one_mul]

lemma recombine [Nonempty D] (f : S → ℝ) :
    mean (fun d => ∑ s, P.cond d s * f s) = ∑ s, P.law s * f s := by
  rw [mean_sum]
  simp_rw [mean_mul_const, P.cond_mean]

lemma average_bounds [Nonempty D] (d : D) (f : S → ℝ) (hf : ∀ s, f s ∈ Set.Icc (0 : ℝ) 1) :
    (∑ s, P.cond d s * f s) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sum_nonneg fun s _ => mul_nonneg (P.cond_nonneg d s) (hf s).1, ?_⟩
  exact (sum_le_sum fun s _ => mul_le_of_le_one_right (P.cond_nonneg d s) (hf s).2).trans
    (P.cond_total d).le

def payoff (z : S → R → ℝ) (de : D × E) : ℝ :=
  ∑ s, P.cond de.1 s * ∑ r, Q.cond de.2 r * z s r

lemma payoff_bounds [Nonempty D] [Nonempty E] (z : S → R → ℝ)
    (hz : ∀ s r, z s r ∈ Set.Icc (0 : ℝ) 1) (de : D × E) :
    P.payoff Q z de ∈ Set.Icc (0 : ℝ) 1 :=
  P.average_bounds de.1 _ fun s => Q.average_bounds de.2 (z s) (hz s)

lemma payoff_mean [Nonempty D] [Nonempty E] (z : S → R → ℝ) :
    mean (P.payoff Q z) = ∑ s, P.law s * ∑ r, Q.law r * z s r := by
  rw [mean_prod]
  unfold payoff
  have h (d : D) : mean (fun e => ∑ s, P.cond d s * ∑ r, Q.cond e r * z s r) =
      ∑ s, P.cond d s * ∑ r, Q.law r * z s r := by
    rw [mean_sum]
    simp_rw [mean_const_mul, Q.recombine]
  simp_rw [h, P.recombine]

lemma payoff_zero (z : S → R → ℝ) (de : D × E)
    (hz : ∀ s r, P.law s ≠ 0 → Q.law r ≠ 0 → P.lead s = de.1 → Q.lead r = de.2 → z s r = 0) :
    P.payoff Q z de = 0 := by
  refine sum_eq_zero fun s _ => ?_
  by_cases hs : P.cond de.1 s = 0
  · exact mul_eq_zero_of_left hs _
  have hs' := P.cond_support de.1 s hs
  refine mul_eq_zero_of_right _ (sum_eq_zero fun r _ => ?_)
  by_cases hr : Q.cond de.2 r = 0
  · exact mul_eq_zero_of_left hr _
  have hr' := Q.cond_support de.2 r hr
  exact mul_eq_zero_of_right _ (hz s r hs'.1 hr'.1 hs'.2 hr'.2)

end Split
#print axioms Split.payoff_bounds
#print axioms Split.payoff_mean
#print axioms Split.payoff_zero
end MIPStar.Connes.Dinur.BridgeFourier
