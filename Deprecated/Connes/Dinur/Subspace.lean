import Deprecated.Connes.Dinur.Sampling
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Subspace inspection. The incidences are on NONZERO frequencies.
Characters and the change of frequency under the matrix maps are from
the paper. This proves the contraction on the coefficient arrays,
the transfer from variance to a missed failure, and the balanced
second moment after the flag. -/
namespace MIPStar.Connes.Dinur.Subspace
open Finset
noncomputable section
set_option maxHeartbeats 2000000

variable {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]
  {p : Ω → ℝ} {δ : ℝ}

theorem supportCS (x : Ω → ℝ) (w : Ω → Prop) [DecidablePred w]
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, ¬ w i → x i = 0)
    (hw : (∑ i, if w i then p i else 0) ≤ δ) :
    (∑ i, p i * x i)^2 ≤ δ * ∑ i, p i * x i ^ 2 := by
  refine le_trans (b := (∑ i, if w i then p i else 0) * ∑ i, p i * x i ^ 2) ?_
    (mul_le_mul_of_nonneg_right hw (sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)))
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · intro i _
    split <;> simp [hp]
  · intro i _
    exact mul_nonneg (hp _) (sq_nonneg _)
  · intro i _
    by_cases h : w i
    · rw [if_pos h]
      ring
    · simp [h,hx i h]

/-- Zero extension of each embedded coefficient array. -/
def liftCoeff [DecidableEq J] (e : I ↪ J) (x : I → ℝ) (j : J) :=
  ∑ i, if e i = j then x i else 0

theorem energy [DecidableEq J] (e : I ↪ J) (x : I → ℝ) :
    (∑ j, liftCoeff e x j ^ 2) = ∑ i, x i ^ 2 := by
  classical
  have cell (j : J) : liftCoeff e x j ^ 2 = ∑ i, if e i = j then x i ^ 2 else 0 := by
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h
      simp [liftCoeff, e.injective.eq_iff]
    push Not at h
    simp [liftCoeff,h]
  simp_rw [cell]
  rw [sum_comm]
  simp

theorem contract [DecidableEq J] (e : Ω → I ↪ J) (x : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (inc : ∀ j, (∑ i, if ∃ a, e i a = j then p i else 0) ≤ δ) :
    (∑ j, (∑ i, p i * liftCoeff (e i) x j)^2) ≤ δ * ∑ a, x a ^ 2 := by
  classical
  have bound (j : J) := supportCS (fun i => liftCoeff (e i) x j)
    (fun i => ∃ a, e i a = j) hp (by
      intro i h
      push Not at h
      simp [liftCoeff,h]) (inc j)
  refine le_trans (sum_le_sum (s := univ) fun j _ => bound j) (le_of_eq ?_)
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum, energy]
  rw [← sum_mul,mass,one_mul]

/-- At fixed play the inspection average vanishes whenever all
inspected comparisons pass. w is the measure of that event. -/
theorem missed (V : Ω → ℝ) (pass : Ω → Prop) [DecidablePred pass]
    (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (hV : ∀ i, pass i → V i = 0) (hδ : 0 ≤ δ)
    {f w : ℝ} (hf : 0 ≤ f) (mean : ∑ i, p i * V i = f)
    (hw : (∑ i, if pass i then p i else 0) = w)
    (variance : ∑ i, p i * V i ^ 2 ≤ f^2 + δ*f*(1-f)) :
    w * f ≤ δ*(1-w) := by
  have rest : (∑ i, if ¬pass i then p i else 0) = 1-w := by
    rw [← mass, ← hw, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by by_cases h : pass i <;> simp [h]
  have hw' : 0 ≤ 1-w := by
    rw [← rest]
    exact sum_nonneg fun i _ => by split <;> simp [hp]
  have h := supportCS V (fun i => ¬pass i) hp (fun i hi => hV i (not_not.mp hi)) rest.le
  rw [mean] at h
  rcases hf.eq_or_lt with z | z
  · rw [← z,mul_zero]
    exact mul_nonneg hδ hw'
  apply le_of_mul_le_mul_right _ z
  have a := h.trans (mul_le_mul_of_nonneg_left variance hw')
  linarith only [a,mul_nonneg (mul_nonneg hδ hw') (sq_nonneg f)]

/-- Finite population variance with a common diagonal and a common
off-diagonal. Apply to the balanced sample weights on a fiber. -/
theorem balanced {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : I → Ω → ℝ) (x : I → E) {α β : ℝ}
    (hd : ∀ i, Sampling.gram p c i i = α)
    (ho : ∀ i j, i ≠ j → Sampling.gram p c i j = β) :
    (∑ ω, p ω * ‖∑ i, c i ω • x i‖ ^ 2) =
      (α-β) * (∑ i, ‖x i‖^2) + β * ‖∑ i, x i‖^2 := by
  classical
  rw [Sampling.expand, ← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h (j : I) :
      Sampling.gram p c i j * inner ℝ (x i) (x j) =
      (if j = i then (α-β)*‖x i‖^2 else 0) + β * inner ℝ (x i) (x j) := by
    by_cases he : j = i
    · subst j
      rw [hd, if_pos rfl, real_inner_self_eq_norm_sq]
      ring
    · rw [ho i j (Ne.symm he), if_neg he, zero_add]
  simp_rw [h]
  simp [sum_add_distrib]

#print axioms supportCS
#print axioms energy
#print axioms contract
#print axioms missed
#print axioms balanced
end
end MIPStar.Connes.Dinur.Subspace
