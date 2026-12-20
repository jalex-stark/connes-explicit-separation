import Connes.GapFormal.ListMoment

/-! Dinur/paper/costpacked.tex. A single choice of the list works
for all pairs. Linearity allows a union bound over differences. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Lists
open Signal Wire Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] {K V U : Type} [Field K]
    [AddCommGroup V] [Module K V] [Fintype V]
    [AddCommGroup U] [Module K U] [Fintype U] [DecidableEq U]


/-- Select a sample satisfying the simultaneous exponential bounds over all inputs (sec:packed). -/
lemma select {Y A : Type} [Fintype Y] [Fintype A] [Nonempty A]
    (p : Draw Y) (f : Y → A → ℝ) {r : ℕ}
    (h : ∀ y x, 0 ≤ f y x) (b : ∀ x, p.E (fun y => f y x) < 8^r)
    (n : Fintype.card A ≤ 2^r) : ∃ y, ∀ x, f y x < 2^(4*r) := by
  have h₁ : p.E (fun y => ∑ x, f y x) < (2:ℝ)^(4*r) := by
    rw [Draw.sum]
    refine lt_of_lt_of_le (sum_lt_sum (s:=univ) (fun x _ => (b x).le)
      ⟨Classical.arbitrary _,mem_univ _,b _⟩) ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right
      (show (Fintype.card A:ℝ) ≤ 2^r by exact_mod_cast n) (by positivity)).trans_eq ?_
    rw [← mul_pow,pow_mul,show (2:ℝ)*8 = 2^4 by norm_num]
  by_contra! h₂
  apply h₁.not_ge
  conv_lhs => rw [← p.const (2^(4*r))]
  refine p.mono fun y => ?_
  obtain ⟨x,hx⟩ := h₂ y
  exact hx.trans (single_le_sum (fun j _ => h y j) (mem_univ x))

variable (K V U I) [Fintype (V →ₗ[K] U)]
/-- Choose one list for which each nonzero vector is killed fewer than four r times (sec:packed). -/
theorem exists_list {r : ℕ} (hr : 0 < r)
    (m : Fintype.card I = 2*Fintype.card U*r) (n : Fintype.card V ≤ 2^r) :
    ∃ v : I → V →ₗ[K] U, ∀ x : V, x ≠ 0 → count (fun g => g x = 0) v < 4*r := by
  let f := fun (v : I → V →ₗ[K] U) (x : V) =>
    if x = 0 then (0:ℝ) else 2^count (fun g : V →ₗ[K] U => g x = 0) v
  let p := Draw.uniform (I → V →ₗ[K] U)
  have hf (v x) : 0 ≤ f v x := by unfold f; split <;> positivity
  have hm (x : V) : p.E (fun v => f v x) < 8^r := by
    by_cases h : x = 0
    · simp only [f,if_pos h,Draw.const]
      positivity
    simp only [f,if_neg h]
    exact moment _ (Fintype.card_pos (α:=U)) hr m (factor K U h)
  obtain ⟨v,h⟩ := select p f hf hm n
  refine ⟨v,fun x hx => ?_⟩
  have e := h x
  rw [show f v x = _ from if_neg hx] at e
  exact (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp e

#print axioms select
#print axioms exists_list
end MIPStar.GapFormal.ScalePrice.Lists
