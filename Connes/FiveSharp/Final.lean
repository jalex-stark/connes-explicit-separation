import Connes.FiveSharp.Five

/-! Quantitative finite weak gap for the length-95 tuple of powers. -/
namespace MIPStar.Connes.FiveSharp

open Crown AltPort

variable {d : ℕ} [NeZero d] {B : Base d} {δ : ℝ}

/-- The direct numerical output, using the exact scale of the lazy Markov map. -/
theorem weak_core (u : B.Inputs δ) : FiniteMatrixWeakGap B.powers (1 / 200) (2 ^ 61 * δ ^ 2) := by
  intro X hx
  rw [← cost_egy]
  have h := lap_gap u X hx
  rw [Base.markov_powers, (metric d).scale', hs_scale, cost_dot,
    abs_of_pos (by norm_num : (0 : ℝ) < 10)] at h
  linarith only [h]

end MIPStar.Connes.FiveSharp
