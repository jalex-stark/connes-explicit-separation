import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Scalar part of the matching-power bound. The analytic input is
the normalized two-event estimate for each exposed subset size. -/
namespace MIPStar.Connes.Dinur.Power
noncomputable section
set_option maxHeartbeats 1000000

/-- a,b and c,d are the nonnegative loss and win amplitudes of two
unit arrays. The square of their inner product is at least 1-2t. -/
theorem events {a b c d ε t : ℝ}
    (ac : 0 ≤ a*c) (ab : a^2+b^2=1) (cd : c^2+d^2=1)
    (common : ε ≤ c^2) (overlap : 1-2*t ≤ (a*c+b*d)^2) :
    ε ≤ 3*(a^2+t) := by
  have ub : a*c+b*d ≤ 1 := by
    nlinarith only [ab,cd,sq_nonneg (a-c),sq_nonneg (b-d)]
  have aux : (c-a)^2 ≤ 1-(a*c+b*d)^2 := by
    have id : 1-(a*c+b*d)^2-(c-a)^2 = 2*(a*c)*(1-(a*c+b*d)) := by
      have e := congrArg (fun z : ℝ => z * d^2) ab
      have f := congrArg (fun z : ℝ => (1-a^2) * z) cd
      dsimp at e f
      linarith only [e,f]
    linarith only [id,mul_nonneg ac (sub_nonneg.mpr ub)]
  nlinarith only [common,aux,overlap,sq_nonneg (3*a-c)]

theorem slope {d u v ε : ℝ} (h : 1 < d) (s : ε ≤ 3*(v-u+u/d)) :
    u/d + ε/(3*(d-1)) ≤ v/(d-1) := by
  have hd : 0 < d := by linarith
  have hw : 0 < d-1 := by linarith
  field_simp at s ⊢
  linarith only [s]

def aux (h j : ℝ) := 2*j*(2*h+j+1)/(27*h^2)

theorem aux_step {h j : ℝ} (hp : 0 < h) (h0 : 1 < 2*h-j) :
    aux h (j+1) ≤ aux h j + 1/(3*(2*h-j-1)) := by
  have hw : 0 < 2*h-j-1 := by linarith
  unfold aux
  field_simp
  nlinarith only [sq_nonneg (h-2*j-2)]

theorem sum_steps {h : ℕ} {K : ℕ → ℝ} {ε : ℝ} (hp : 0 < h)
    (he : 0 ≤ ε) (base : K 0 = 0)
    (step : ∀ j : ℕ, j < h → ε ≤ 3*(K (j+1)-K j+K j/(2*h-j))) :
    2*h*ε/9 ≤ K h := by
  have pos : 0 < (h:ℝ) := by exact_mod_cast hp
  have go (j : ℕ) (hj : j ≤ h) : ε*aux h j ≤ K j/(2*h-j) := by
    induction j with
    | zero => simp [base,aux]
    | succ j ih =>
      have lt : (j:ℝ)+1 ≤ h := by exact_mod_cast hj
      have gt : 1 < 2*(h:ℝ)-j := by linarith
      rw [Nat.cast_succ,←sub_sub]
      apply (mul_le_mul_of_nonneg_left (aux_step pos gt) he).trans
      rw [mul_add,← mul_div_assoc,mul_one]
      exact (add_le_add (ih (by omega)) le_rfl).trans (slope gt (step j hj))
  have fin := go h (by omega)
  rw [show 2*(h:ℝ)-h=h by ring,le_div_iff₀ pos] at fin
  apply le_trans _ fin
  unfold aux
  field_simp
  nlinarith only [he,mul_nonneg he pos.le]

theorem log_step {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    1-q/p ≤ -Real.log q- -Real.log p := by
  have s := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at s
  linarith only [s]

/-- Conditional result. The hypothesis 'transfer' is the conclusion
of the matching exposure argument before telescoping. -/
theorem repeated {h : ℕ} {p : ℕ → ℝ} {ε : ℝ} (hp : 0 < h)
    (he : 0 ≤ ε) (base : p 0 = 1) (mono : Antitone p)
    (transfer : ∀ j : ℕ, j < h → 0 < p (j+1) →
       ε ≤ 3*(1-p (j+1)/p j + (-Real.log (p j))/(2*h-j))) :
    p (2*h) ≤ Real.exp (-(2*h*ε/9)) := by
  by_cases hz : 0 < p h
  · apply (mono (show h ≤ 2*h by omega)).trans
    rw [← Real.log_le_iff_le_exp hz,le_neg]
    apply sum_steps (K:=fun i => -Real.log (p i)) hp he (by simp [base])
    intro j hj
    have a := hz.trans_le (mono hj.le)
    have b := hz.trans_le (mono (show j+1 ≤ h from hj))
    exact (transfer j hj b).trans (by
      linarith only [log_step a b])
  · exact (mono (show h ≤ 2*h by omega)).trans
      ((not_lt.mp hz).trans (Real.exp_pos _).le)

def nextLen (n m l : ℕ) := n * (2*m + 2*l)

theorem ticket_budget :
    4 * 126^2 * 12221 ≤ (2:ℕ)^30 ∧
    2^284 = (2:ℕ)^276 * 256 ∧ 256 * 10 > (9*32*7:ℕ) ∧
    nextLen 824 14000000 (nextLen 2250000 (2^44)
      (nextLen (3*2^33) (7*2^284) (2*2^284))) < 2^356 := by decide +kernel

theorem ticket_rate :
    4 * Real.exp (-((2:ℝ)^284 * (1/2)^276 / 9)) ≤ (1/2:ℝ)^30 := by
  suffices e : Real.exp (-((2:ℝ)^284 * (1/2)^276 / 9)) ≤ (1/2:ℝ)^32 by
    linarith only [e]
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp,Real.log_pow,
    Real.log_div (by norm_num) (by norm_num), Real.log_one]
  have eq : (2:ℝ)^284 * (1/2)^276 = 256 := by
    rw [show 284 = 8+276 by rfl, pow_add,mul_assoc,←mul_pow]
    norm_num
  rw [eq]
  norm_num
  linarith only [Real.log_two_lt_d9]

#print axioms ticket_rate
#print axioms events
#print axioms sum_steps
#print axioms repeated
#print axioms ticket_budget
end
end MIPStar.Connes.Dinur.Power
