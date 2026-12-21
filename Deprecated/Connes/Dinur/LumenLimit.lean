import Connes.Dinur.LumenLimit

/-! Declarations formerly in `Connes.Dinur.LumenLimit` that no main theorem uses. -/

/-! The 10 exposure inequalities and four upper tails suffice. The
numerical consequence has no list of values at positive counts as input. -/
namespace MIPStar.Connes.Dinur.LumenRun
open CountLaw Finset Real
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

theorem capped {p : ℕ → ℝ} {s : ℝ} (hp : ∀ f ≤ 6278, 0 ≤ p f)
    (mass : ∑ f ∈ range 6279, p f = 1)
    (exposure : ∀ i, (cuts i).Valid 6278 p)
    (loss : s ≤ p 0 + 4*exp (-(87/10))) :
    s < 0.499942 := by
  have e := sum_le_exp_of_nonneg (x:=87/100) (by norm_num) 10
  norm_num [sum_range_succ,Nat.factorial] at e
  have b : 2.38691 ≤ exp (87/100) := by linarith only [e]
  have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.38691) b 10
  rw [← exp_nat_mul,show (↑(10:ℕ):ℝ)*(87/100)=87/10 by norm_num] at g
  have tail : exp (-(87/10)) ≤ 1/2.38691^10 := by
    rw [exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by norm_num)]
    exact g
  linarith only [loss,tail,count_bound hp mass exposure]

theorem bits :
    2*(4843539+1890161) = (13467400:ℕ) ∧
    2*((4843539+7)/8 + (1890161+7)/8) = (1683428:ℕ) := by decide +kernel

theorem question : 6278*746908204 + 154448295288 = (4843538*10^6:ℕ) ∧
    87*(3*6278*185390470605+154448295288*2093)*10^6 ≤ (15*154448295288^2:ℕ) := by decide +kernel
#print axioms question

theorem answer : 6278*288438804 + 79342188488 = (1890161*10^6:ℕ) ∧
    87*(3*6278*48051570872+79342188488*1188)*10^6 ≤ (15*79342188488^2:ℕ) := by decide +kernel
#print axioms answer

/-- The paper proof needs the exposure inequalities only at uncapped
success at least 49 percent. The four upper tails enter as one premise. -/
theorem conditional {p : ℕ → ℝ} {s : ℝ} (hp : ∀ f ≤ 6278, 0 ≤ p f)
    (mass : ∑ f ∈ range 6279, p f = 1)
    (exposure : 0.49 ≤ p 0 → ∀ i, (cuts i).Valid 6278 p)
    (loss : s ≤ p 0 + 4*exp (-(87/10))) :
    s < 0.499942 := by
  by_cases h : 0.49 ≤ p 0
  · exact capped hp mass (exposure h) loss
  have e := sum_le_exp_of_nonneg (x:=87/10) (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at e
  have tail : exp (-(87/10)) ≤ 1/1000 := by
    rw [exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by norm_num)]
    linarith only [e]
  linarith only [h,loss,tail]
#print axioms conditional

#print axioms capped
#print axioms bits
end
end MIPStar.Connes.Dinur.LumenRun
