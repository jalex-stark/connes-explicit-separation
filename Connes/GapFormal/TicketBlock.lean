import Connes.GapFormal.Ticket
import Connes.GapFormal.Schedules

/-! PRODUCT_CODE.md §4 and correl.tex, eq:update. The 256-block starting power
uses the verified Ticket comparison and uniform question law. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option exponentiation.threshold 320

/-- The first block calculation of PRODUCT_CODE.md §4 gives exponent greater than 4.48. -/
lemma ticket_start_rate :
    Real.exp (-((1/2:ℝ)^276 * (35868365*((2^273:ℕ):ℝ))/1000000)) ≤ 1/80 := by
  have k := Real.sum_le_exp_of_nonneg (x:=448/100) (by norm_num) 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at k
  have e : (80:ℝ) ≤ Real.exp (448/100) := by linarith only [k]
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (e.trans (Real.exp_le_exp.mpr (by norm_num)))

/-- The first powered comparison of PRODUCT_CODE.md §4, as an integer game. -/
theorem ticket_product_start :
    (powerTable Connes.Dinur.Ticket.spec.game (2^281)).coValue = 1 ∧
    (powerTable Connes.Dinur.Ticket.spec.game (2^281)).qValue ≤ 1/80 := by
  letI : Nonempty (Fin Ticket.spec.game.nX) := inferInstanceAs (Nonempty (Fin 121))
  letI : Nonempty (Fin Ticket.spec.game.nY) := inferInstanceAs (Nonempty (Fin 101))
  letI : Nonempty (Fin Ticket.spec.game.nA) := inferInstanceAs (Nonempty (Fin 4))
  letI : Nonempty (Fin Ticket.spec.game.nB) := inferInstanceAs (Nonempty (Fin 4))
  have corr := uniform_correlation Ticket.spec.game.toGame Ticket.ticket_summary.2.1
  have k := block_power Ticket.spec.game.toGame (h:=2^273) ticket_comparison
    Ticket.q_bound (by positivity) Ticket.co_one corr (by positivity)
  rw [show 256*2^273 = (2^281:ℕ) by decide] at k
  rw [(table_values _ _).1,(table_values _ _).2]
  exact ⟨k.1,k.2.trans ticket_start_rate⟩

#print axioms ticket_start_rate
#print axioms ticket_product_start
end MIPStar.GapFormal
