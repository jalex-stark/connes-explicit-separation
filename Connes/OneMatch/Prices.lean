module

public import Connes.OneMatch.Greedy
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
/-! Convert the selected edge costs to vertex prices. -/
namespace MIPStar.Connes.OneMatch

open ThomGame.Analysis Finset
noncomputable section

variable {I : Type*} [DecidableEq I] (c : I → I → ℝ) (M : Finset (I × I))

def toll (e : M) (i : I) : ℝ :=
  (if i = e.val.1 then c e.val.1 e.val.2 else 0) +
  (if i = e.val.2 then c e.val.1 e.val.2 else 0)

def price (ρ : ℝ) (i : I) := ρ + 128 * ∑ e : M, toll c M e i

variable {ρ : ℝ} {c M}

theorem toll_nonneg (hc : ∀ i j, 0 ≤ c i j) (e : M) (i : I) : 0 ≤ toll c M e i := by
  unfold toll
  split_ifs <;> exact add_nonneg (by first | exact hc _ _ | exact le_rfl)
    (by first | exact hc _ _ | exact le_rfl)

theorem base (hc : ∀ i j, 0 ≤ c i j) (i : I) : ρ ≤ price c M ρ i := by
  unfold price
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun e _ => toll_nonneg hc e i))

theorem incident (hc : ∀ i j, 0 ≤ c i j) (hρ : 0 ≤ ρ) (e : M) {i : I}
    (hi : i ∈ finitePairEndpoints e.val) :
    128*c e.val.1 e.val.2 ≤ price c M ρ i := by
  have he : c e.val.1 e.val.2 ≤ toll c M e i := by
    unfold toll
    rcases (mem_finitePairEndpoints _ _).mp hi with rfl|rfl
    · rw [ite_eq_left rfl]
      exact le_add_of_nonneg_right (by split <;> first | exact hc _ _ | exact le_rfl)
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact le_add_of_nonneg_left (by split <;> first | exact hc _ _ | exact le_rfl)
  exact (mul_le_mul_of_nonneg_left (he.trans (single_le_sum
    (fun f _ => toll_nonneg hc f i) (mem_univ e))) (by norm_num)).trans
      (le_add_of_nonneg_left hρ)

theorem covered (hc : ∀ i j, 0 ≤ c i j) (hρ : 0 ≤ ρ) {i j : I}
    (he : Covers c M (i,j)) :
    128*c i j ≤ max (price c M ρ i) (price c M ρ j) := by
  obtain ⟨f,hf,hl,hf'⟩ := he
  refine (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 128)).trans ?_
  rcases hf' with h|h
  · exact (incident hc hρ (⟨f,hf⟩ : M) h).trans (le_max_left _ _)
  exact (incident hc hρ (⟨f,hf⟩ : M) h).trans (le_max_right _ _)

theorem total [Fintype I] (μ : I → ℝ) (hm : ∑ i, μ i = 1) :
    (∑ i, price c M ρ i * μ i) =
      ρ + 128 * ∑ e : M, c e.val.1 e.val.2 * (μ e.val.1 + μ e.val.2) := by
  simp only [price,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,hm,mul_one,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [toll,add_mul,ite_mul,Finset.sum_add_distrib,mul_add]

end
end MIPStar.Connes.OneMatch
