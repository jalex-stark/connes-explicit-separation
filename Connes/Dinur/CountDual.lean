import Connes.Dinur.CountLaw

/-! A weighted finite dual for the all-win probability. Prices are hypotheses
on random-subset success. No independence of answers is used. -/
namespace MIPStar.Connes.Dinur.CountLaw
open Real Finset
noncomputable section
set_option maxHeartbeats 1000000

structure Cut where
  j : ℕ
  gain : ℝ
  slope : ℝ
  offset : ℝ
  weight : ℝ

def Cut.Valid (c : Cut) (N : ℕ) (p : ℕ → ℝ) : Prop :=
  c.j < N ∧ 0 ≤ c.slope ∧ 0 ≤ c.weight ∧
  pass N p c.j * (c.gain*(N-(c.j:ℝ)) + c.slope*log (pass N p c.j)) ≤
  (pass N p c.j - pass N p (c.j+1)) * (N-(c.j:ℝ))

def Cut.level (c : Cut) (N : ℕ) : ℝ :=
  c.gain*(N-(c.j:ℝ)) + c.slope*(1-c.offset)

def Cut.value (c : Cut) (N f : ℕ) : ℝ :=
  c.weight*(avoid N c.j f * (c.level N - f))

def Cut.bound (c : Cut) : ℝ := c.weight*(c.slope*exp (-c.offset))

theorem price {c : Cut} {N : ℕ} {p : ℕ → ℝ}
    (hp : ∀ f ≤ N, 0 ≤ p f) (hc : c.Valid N p) :
    (∑ f ∈ range (N+1), p f * c.value N f) ≤ c.bound := by
  obtain ⟨hj,hl,hw,h⟩ := hc
  have hn : 0 ≤ pass N p c.j :=
    sum_nonneg fun f hf => mul_nonneg (hp f (Nat.le_of_lt_succ (mem_range.mp hf)))
      (avoid_nonneg _ _ _)
  have e := mul_le_mul_of_nonneg_left (tangent c.offset hn) hl
  have u : pass N p c.j * c.level N -
      (pass N p c.j - pass N p (c.j+1)) * (N-(c.j:ℝ)) ≤
      c.slope*exp (-c.offset) := by
    unfold Cut.level
    linarith only [e,h]
  rw [moment hj] at u
  unfold Cut.bound
  apply le_trans _ (mul_le_mul_of_nonneg_left u hw)
  unfold pass
  rw [sum_mul,← sum_sub_distrib,mul_sum]
  exact le_of_eq (sum_congr rfl fun f _ => by unfold Cut.value; ring)

variable {ι : Type*} [Fintype ι]

def score (N : ℕ) (c : ι → Cut) (f : ℕ) : ℝ := ∑ i, (c i).value N f

theorem dual {N : ℕ} {p : ℕ → ℝ} {c : ι → Cut} {z v b : ℝ}
    (hp : ∀ f ≤ N, 0 ≤ p f) (mass : ∑ f ∈ range (N+1), p f = 1)
    (valid : ∀ i, (c i).Valid N p)
    (zero : v ≤ score N c 0)
    (positive : ∀ f, 0 < f → f ≤ N → z ≤ score N c f)
    (cost : ∑ i, (c i).bound ≤ b) (h : z < v) :
    pass N p N ≤ (b-z)/(v-z) := by
  have upper : (∑ f ∈ range (N+1), p f * score N c f) ≤ b := by
    simp only [score,mul_sum]
    rw [sum_comm]
    exact le_trans (sum_le_sum fun i _ => price hp (valid i)) cost
  have lower : (∑ f ∈ range (N+1), (p f*z +
      if f = 0 then p 0*(v-z) else 0)) ≤ b := by
    refine le_trans (sum_le_sum fun f hf => ?_) upper
    by_cases eq : f = 0
    · subst f
      rw [if_pos rfl]
      linarith only [mul_le_mul_of_nonneg_left zero (hp 0 (Nat.zero_le _))]
    · rw [if_neg eq,add_zero]
      have fit := Nat.le_of_lt_succ (mem_range.mp hf)
      exact mul_le_mul_of_nonneg_left (positive f (Nat.pos_of_ne_zero eq) fit) (hp f fit)
  rw [sum_add_distrib,← sum_mul,mass,sum_ite_eq',if_pos (by simp : 0 ∈ range (N+1))]
    at lower
  rw [all_tests,le_div_iff₀ (sub_pos.mpr h)]
  linarith only [lower]

#print axioms price
#print axioms dual
end
end MIPStar.Connes.Dinur.CountLaw
