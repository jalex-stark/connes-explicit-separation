import Connes.GapFormal.Lengths

/-! Dinur/paper/costterminal.tex and Signal/LUMEN.md. Apply the exponential
majorant in SlotTail.lean to the exact distribution of one player's lengths. -/
noncomputable section
namespace MIPStar.GapFormal.Signal.Lumen
open Finset Connes.Dinur.Packing Tariff
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/-- The Lumen marginal is nonnegative (sec:terminal). -/
private lemma positive (i : Kind) : 0 ≤ lumenRates.marginal i := by
  obtain ⟨x,k|j⟩ := i
  · cases x <;> fin_cases k <;>
      norm_num [marginal, rho, mu, nu, total, Measured.total, variation, lumenRates]
  · cases x <;> norm_num [marginal, rho, mu, nu, total, Measured.total, variation, lumenRates]

/-- The Lumen marginal is normalized (sec:terminal). -/
private lemma normalized : ∑ i, lumenRates.marginal i = 1 := by
  rw [unit_mass]
  norm_num [Matrix.cons_val_two, evaluate, marginal, rho, mu, nu, total,
    Measured.total, variation, lumenRates]

/-- Check both moment bounds for the Lumen question width (sec:terminal). -/
private lemma q_price : lumenRates.PriceCheck lumenRates.questions 18
    (746908204/1000000) (185390470605/1000000) := by
  norm_num [Matrix.cons_val_two, PriceCheck, evaluate, marginal, rho, mu, nu, total,
    Measured.total, variation,
    questions, lumenRates]

/-- Check both moment bounds for the Lumen answer width (sec:terminal). -/
private lemma a_price : lumenRates.PriceCheck lumenRates.answers 0
    (288438804/1000000) (48051570872/1000000) := by
  norm_num [Matrix.cons_val_two, PriceCheck, evaluate, marginal, rho, mu, nu, total,
    Measured.total, variation,
    answers, lumenRates]

/-- Question widths, allowing the upward rounding of the one-slot mean (sec:terminal). -/
theorem questions_law : Law lumenRates.marginal (fun i => lumenRates.questions i)
    (746908204/1000000) (185390470605/1000000) 2093 := by
  refine check_law lumenRates _ _ _ _ _ positive normalized lumenRates.linear_questions q_price ?_
  rintro ⟨z,k|j⟩
  · cases z <;> fin_cases k <;> norm_num [questions, lumenRates, abs_le]
  · have h : (j.val:ℝ) < 19 := by exact_mod_cast j.isLt
    norm_num [questions, lumenRates, abs_le]
    constructor <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) j.val]

/-- Answer widths are completely determined by the local prompt (sec:terminal). -/
theorem answers_law : Law lumenRates.marginal (fun i => lumenRates.answers i)
    (288438804/1000000) (48051570872/1000000) 1188 := by
  refine check_law lumenRates _ _ _ _ _ positive normalized lumenRates.linear_answers a_price ?_
  rintro ⟨z,k|j⟩
  · fin_cases k <;> norm_num [answers, lumenRates, abs_le]
  · norm_num [answers, abs_le]

/-- Both per-player tails at the actual caps, with the question flag reserved (sec:terminal). -/
theorem tails : lumenRates.widths.Tail 6278 4843538 1890161 (87/10) := by
  constructor
  · apply questions_law.tail (s := 60728243/500000000000) <;> norm_num [poly]
  · apply answers_law.tail (s := 47640481/200000000000) <;> norm_num [poly]

#print axioms questions_law
#print axioms answers_law
#print axioms tails
end MIPStar.GapFormal.Signal.Lumen
