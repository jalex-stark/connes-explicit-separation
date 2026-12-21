import Connes.Dinur.SecantTransfer

/-! Declarations formerly in `Connes.Dinur.SecantTransfer` that no main theorem uses. -/

/-! Three scalar tests with different Bernoulli inspection rates.
No probabilities for any nonzero count enter the arithmetic checks. -/
namespace MIPStar.Connes.Dinur.SecantRun
open Inspect Real Finset Transfer
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

theorem from_trials {p : ℕ → ℝ} {s : ℝ} (counts : Counts 4048 p)
    (tr : 0.49 ≤ p 0 → ∀ i, (cuts i).Test 4048 4048 p (rates i) (prices i))
    (tails : s ≤ p 0 + 4*exp (-(87/10))) :
    s < 0.499978 := by
  have e := sum_le_exp_of_nonneg (x:=87/100) (by norm_num) 10
  norm_num [sum_range_succ,Nat.factorial] at e
  have b : (238691/100000:ℝ) ≤ exp (87/100) := by linarith only [e]
  have g := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 238691/100000) b 10
  rw [← exp_nat_mul,show (↑(10:ℕ):ℝ)*(87/100)=87/10 by norm_num] at g
  have tail : exp (-(87/10)) ≤ 1/(238691/100000:ℝ)^10 := by
    rw [exp_neg,one_div,inv_le_inv₀ (exp_pos _) (by norm_num)]
    exact g
  by_cases hp : 0.49 ≤ p 0
  · linarith only [tails,tail,uncapped counts hp (tr hp)]
  · linarith only [tails,tail,hp]

theorem bits :
    2*(2060303+1268503) = (6657612:ℕ) ∧
    2*((2060303+7)/8 + (1268503+7)/8) = (832202:ℕ) := by decide +kernel

#print axioms from_trials
#print axioms bits
end
end MIPStar.Connes.Dinur.SecantRun
