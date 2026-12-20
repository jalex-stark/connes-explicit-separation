import Connes.GapFormal.Selective

/-! Dinur/paper/costrest.tex eq:inspect. Integrate the skip coin at one
slot. On every outcome the actual tilted survival is no greater than the
tilted mass obtained by dropping the inspection at that coordinate. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Coin
open Finset
set_option maxHeartbeats 800000

variable {n : ℕ} (a : Fin n → ℝ) (V : Fin n → Bool) {q : ℝ}

/-- Each inspection mask has nonnegative weight (eq:inspect). -/
lemma inspect_nn (h : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (b : Mask n) : 0 ≤ mass (inspect a q) b := by
  apply prod_nonneg
  intro i _
  have e := skip_bounds hq (h i)
  unfold inspect
  split
  · exact sub_nonneg.mpr e.2
  · exact e.1

/-- At an uninspected position use an arbitrary signed linear payment. The conditional test on
all remaining positions is unaffected (eq:inspect). -/
lemma marked_sum (k : Fin n → ℝ) (q : ℝ) :
    (∑ b, mass (kept a V q) b * ∑ i ∈ (inspected b)ᶜ, k i) =
    ∑ i, skip q (a i)*k i*rest (single a V q) i := by
  have he (b : Mask n) : (∑ i ∈ (inspected b)ᶜ, k i) =
      ∑ i, if b i then 0 else k i := by
    rw [show (inspected b)ᶜ = univ.filter (fun i => b i ≠ true) by ext i; simp [inspected],
      sum_filter]
    exact sum_congr rfl fun i _ => by cases b i <;> simp
  simp_rw [he,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simpa only [kept,inspect,Bool.false_and,Bool.false_eq_true,if_true,if_false,mul_zero,
    add_zero] using mark _ (kept_add a V q) i (fun t => if t then 0 else k i)

/-- Dropping one survival factor can only increase the product (eq:inspect). -/
lemma drop_one (h : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (i : Fin n) :
    pass a V q ≤ rest (single a V q) i := by
  have e (i) := skip_bounds hq (bad_bounds a V h i)
  unfold pass rest
  rw [← mul_prod_erase _ _ (mem_univ i)]
  exact mul_le_of_le_one_left (prod_nonneg fun j _ => (e j).1) (e i).2

/-- The entropy sum for the mask will fund the right side. The left side contains the tilt with
the *actual* survival and the derivative count (eq:inspect). -/
theorem fund (h : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (w k : Fin n → ℝ) (t : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hk : ∀ i, skip q (a i)*k i = w i - t*(bad a V i*q)) :
    pass a V q * (∑ i, w i) - t*loss a V q ≤
      ∑ b, mass (kept a V q) b * ∑ i ∈ (inspected b)ᶜ, k i := by
  rw [marked_sum,loss,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [hk,sub_mul,mul_assoc t,mul_comm (pass _ _ _)]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (drop_one a V h hq i) (hw i)) le_rfl

#print axioms marked_sum
#print axioms fund
end MIPStar.GapFormal.ScalePrice.Coin
