import Connes.GapFormal.Lengths

/-! Dinur/paper/costterminal.tex and Signal/BEAM.md. Apply the exponential
majorant in SlotTail.lean to the exact distribution of one player's lengths. -/
noncomputable section
namespace MIPStar.GapFormal.Signal.Beam
open Finset Connes.Dinur.Packing Tariff
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/-- The Beam marginal is nonnegative (sec:terminal). -/
private lemma positive (i : Kind) : 0 ≤ beamRates.marginal i := by
  obtain ⟨x,k|j⟩ := i
  · cases x <;> fin_cases k <;>
      norm_num [marginal, rho, mu, nu, total, Measured.total, variation, beamRates]
  · cases x <;> norm_num [marginal, rho, mu, nu, total, Measured.total, variation, beamRates]

/-- The Beam marginal is normalized (sec:terminal). -/
private lemma normalized : ∑ i, beamRates.marginal i = 1 := by
  rw [unit_mass]
  norm_num [Matrix.cons_val_two, evaluate, marginal, rho, mu, nu, total,
    Measured.total, variation, beamRates]

/-- Check both moment bounds for the Beam question width (sec:terminal). -/
private lemma q_price : beamRates.PriceCheck beamRates.questions 18
    (635826251/1000000) (167919638233/1000000) := by
  norm_num [Matrix.cons_val_two, PriceCheck, evaluate, marginal, rho, mu, nu, total,
    Measured.total, variation,
    questions, beamRates]

/-- Check both moment bounds for the Beam answer width (sec:terminal). -/
private lemma a_price : beamRates.PriceCheck beamRates.answers 0
    (298223989/1000000) (50351874501/1000000) := by
  norm_num [Matrix.cons_val_two, PriceCheck, evaluate, marginal, rho, mu, nu, total,
    Measured.total, variation,
    answers, beamRates]

/-- Question widths, allowing the upward rounding of the one-slot mean (sec:terminal). -/
theorem questions_law : Law beamRates.marginal (fun i => beamRates.questions i)
    (635826251/1000000) (167919638233/1000000) 1911 := by
  refine check_law beamRates _ _ _ _ _ positive normalized beamRates.linear_questions q_price ?_
  rintro ⟨z,k|j⟩
  · cases z <;> fin_cases k <;> norm_num [questions, beamRates, abs_le]
  · have h : (j.val:ℝ) < 19 := by exact_mod_cast j.isLt
    norm_num [questions, beamRates, abs_le]
    constructor <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) j.val]

/-- Answer widths are completely determined by the local prompt (sec:terminal). -/
theorem answers_law : Law beamRates.marginal (fun i => beamRates.answers i)
    (298223989/1000000) (50351874501/1000000) 1188 := by
  refine check_law beamRates _ _ _ _ _ positive normalized beamRates.linear_answers a_price ?_
  rintro ⟨z,k|j⟩
  · fin_cases k <;> norm_num [answers, beamRates, abs_le]
  · norm_num [answers, abs_le]

/-- Both per-player tails at the actual caps, with the question flag reserved (sec:terminal). -/
theorem tails : beamRates.widths.Tail 5852 3862701 1823702 (87/10) := by
  constructor
  · apply questions_law.tail (s := 6609643/50000000000) <;> norm_num [poly]
  · apply answers_law.tail (s := 120486319/500000000000) <;> norm_num [poly]

#print axioms questions_law
#print axioms answers_law
#print axioms tails
end MIPStar.GapFormal.Signal.Beam
