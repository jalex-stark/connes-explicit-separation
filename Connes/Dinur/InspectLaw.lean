import Connes.Dinur.DirectCost

/-! Selective inspections. H has a law on the integers from zero to M.
A slot of weight h is skipped in the analysis with probability q^h.
Only the resulting scalar exposure, entropy and covariance estimates
on a fresh slot are inputs to the transfer. -/
namespace MIPStar.Connes.Dinur.Inspect
open Real Finset Transfer
noncomputable section
set_option maxHeartbeats 1800000

structure Row where
  num : ℕ
  gain : ℝ
  slope : ℝ
  offset : ℝ
  weight : ℕ

def den : ℕ := 10^10
def Row.q (c : Row) : ℝ := c.num / (den:ℝ)
def Row.pass (c : Row) (M : ℕ) (p : ℕ → ℝ) : ℝ :=
  ∑ f ∈ range (M+1), p f * c.q^f
def Row.loss (c : Row) (M : ℕ) (p : ℕ → ℝ) : ℝ :=
  ∑ f ∈ range (M+1), p f * c.q^f * f
def Row.level (c : Row) (N : ℕ) : ℝ := c.gain*N+c.slope*(1-c.offset)
def Row.eval (c : Row) (N f : ℕ) : ℝ :=
  c.q^f * (c.weight*c.level N - f*c.weight)
def Row.cost (c : Row) : ℝ := c.weight*(c.slope*exp (-c.offset))
def Row.Ok (c : Row) (r : Rates) (a : Price) : Prop :=
  c.num ≤ den ∧ 0 ≤ c.slope ∧ Pays r a c.gain c.slope

def Row.Test (c : Row) (N M : ℕ) (p : ℕ → ℝ) (r : Rates) (a : Price) : Prop :=
  Nonempty (DirectTrial r a (c.pass M p) (c.pass M p - c.loss M p/N) N)

theorem price {N M : ℕ} {p : ℕ → ℝ} {r : Rates} {a : Price} {c : Row}
    (hn : 0 < N) (counts : Counts M p) (lo : 0.49 ≤ p 0)
    (ok : c.Ok r a) (test : c.Test N M p r a) :
    (∑ f ∈ range (M+1), p f * c.eval N f) ≤ c.cost := by
  obtain ⟨t⟩ := test
  obtain ⟨fit,hl,paid⟩ := ok
  have q0 : 0 ≤ c.q := by unfold Row.q; positivity
  have q1 : c.q ≤ 1 := by
    unfold Row.q
    exact div_le_one_of_le₀ (by exact_mod_cast fit) (by positivity)
  have pn : 0.49 ≤ c.pass M p := by
    have x : p 0 * c.q^0 ≤ c.pass M p := by
      apply single_le_sum (f := fun f => p f * c.q^f) _ (show 0 ∈ range (M+1) by simp)
      exact fun f hf => mul_nonneg (counts.pos f (Nat.le_of_lt_succ (mem_range.mp hf)))
        (pow_nonneg q0 f)
    exact lo.trans (by simpa using x)
  have hi : c.pass M p ≤ 1 := by
    apply le_trans _ counts.mass.le
    exact sum_le_sum fun f hf => mul_le_of_le_one_right
      (counts.pos f (Nat.le_of_lt_succ (mem_range.mp hf))) (pow_le_one₀ q0 q1)
  have dn : 0 ≤ c.loss M p := sum_nonneg fun f hf =>
    mul_nonneg (mul_nonneg (counts.pos f (Nat.le_of_lt_succ (mem_range.mp hf)))
      (pow_nonneg q0 f)) (by positivity)
  let w : Trial r a (c.pass M p) (c.pass M p - c.loss M p/N) N :=
    ⟨t.d,0,t.y,0,t.dn,le_rfl,t.yn,by simpa using sqrt_le_sqrt t.cost,
     by simp,by simpa using t.covariance,by simpa using t.entropy⟩
  have h := w.affine paid pn hi (sub_le_self _ (div_nonneg dn (by positivity)))
    (by positivity)
  rw [sub_sub_cancel,div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)] at h
  have e := mul_le_mul_of_nonneg_left
    (CountLaw.tangent c.offset (by linarith : 0 ≤ c.pass M p)) hl
  have u : c.pass M p * c.level N - c.loss M p ≤
        c.slope*exp (-c.offset) := by
    unfold Row.level
    linarith only [e,h]
  apply le_trans _ (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (c.weight:ℝ)))
  unfold Row.pass Row.loss
  rw [sum_mul,← sum_sub_distrib,mul_sum]
  exact le_of_eq (sum_congr rfl fun f _ => by unfold Row.eval; ring)

variable {ι : Type*} [Fintype ι]
def score (N : ℕ) (c : ι → Row) (f : ℕ) := ∑ i, (c i).eval N f

theorem dual {N M L : ℕ} {p : ℕ → ℝ} {c : ι → Row} {z v b : ℝ}
    {r : ι → Rates} {a : ι → Price}
    (hn : 0 < N) (counts : Counts M p) (lo : 0.49 ≤ p 0)
    (skip : ∀ f, 0 < f → f < L → p f = 0)
    (ok : ∀ i, (c i).Ok (r i) (a i))
    (test : ∀ i, (c i).Test N M p (r i) (a i))
    (zero : v ≤ score N c 0)
    (positive : ∀ f, L ≤ f → f ≤ M → z ≤ score N c f)
    (cost : ∑ i, (c i).cost ≤ b) (h : z < v) :
    p 0 ≤ (b-z)/(v-z) := by
  have upper : (∑ f ∈ range (M+1), p f * score N c f) ≤ b := by
    simp only [score,mul_sum]
    rw [sum_comm]
    exact le_trans (sum_le_sum fun i _ => price hn counts lo (ok i) (test i)) cost
  have lower : (∑ f ∈ range (M+1), (p f*z +
      if f = 0 then p 0*(v-z) else 0)) ≤ b := by
    refine le_trans (sum_le_sum fun f hf => ?_) upper
    by_cases eq : f = 0
    · subst f
      rw [if_pos rfl]
      linarith only [mul_le_mul_of_nonneg_left zero (counts.pos 0 (Nat.zero_le _))]
    · rw [if_neg eq,add_zero]
      have fit := Nat.le_of_lt_succ (mem_range.mp hf)
      by_cases he : f < L
      · rw [skip f (Nat.pos_of_ne_zero eq) he,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (positive f (le_of_not_gt he) fit) (counts.pos f fit)
  rw [sum_add_distrib,← sum_mul,counts.mass,sum_ite_eq',if_pos (by simp : 0 ∈ range (M+1))]
    at lower
  rw [le_div_iff₀ (sub_pos.mpr h)]
  linarith only [lower]

/-- A row has a nondecreasing tail. -/
def Row.Ready (c : Row) (N T : ℕ) : Prop :=
  c.num ≤ den ∧ c.q ≤ (1-c.q)*(T-c.level N)

theorem Row.tail {c : Row} {N T f : ℕ} (hr : c.Ready N T) (hf : T ≤ f) :
    c.eval N T ≤ c.eval N f := by
  have q0 : 0 ≤ c.q := by unfold Row.q; positivity
  have q1 : c.q ≤ 1 := by
    unfold Row.q
    exact div_le_one_of_le₀ (by exact_mod_cast hr.1) (by positivity)
  induction hf with
  | refl => exact le_rfl
  | @step f le ih =>
    have est : c.q ≤ (1-c.q)*(f-c.level N) := hr.2.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub (show (T:ℝ) ≤ f by exact_mod_cast le) le_rfl)
        (sub_nonneg.mpr q1))
    apply ih.trans
    unfold Row.eval
    rw [pow_succ,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_left est
      (show 0 ≤ c.q^f * (c.weight:ℝ) by positivity)]

theorem score_tail {N T f : ℕ} {c : ι → Row}
    (hr : ∀ i, (c i).Ready N T) (hf : T ≤ f) :
    score N c T ≤ score N c f :=
  sum_le_sum fun i _ => Row.tail (hr i) hf

#print axioms price
#print axioms dual
#print axioms score_tail
end
end MIPStar.Connes.Dinur.Inspect
