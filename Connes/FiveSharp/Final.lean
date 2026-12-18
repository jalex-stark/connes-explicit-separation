module

public import Connes.FiveSharp.Five

@[expose] public section
/-! Quantitative finite weak gap for the length-95 tuple of powers. -/
namespace MIPStar.Connes.FiveSharp

open Crown ThomGame.Analysis

variable {d : ℕ} [NeZero d] {B : Base d} {δ : ℝ}

/-- The pointwise Markov gap has no positivity or contractivity assumption on X. -/
theorem pointwise (B : Base d) (X : CMatrix d) {e : ℝ}
    (h : ∀ i j, Shift e (B.H i) (B.H j) X) :
    1 / 200 * matrixCoordinateEnergy B.powers X ≤
      hsNorm (X - matrixLazyMarkov B.powers X) ^ 2 + (524288 / 100) * e ^ 2 := by
  rw [← cost_egy]
  have ht := lap_pointwise B X h
  rw [Base.markov_powers, (metric d).scale', hs_scale, cost_dot,
    abs_of_pos (by norm_num : (0 : ℝ) < 10)] at ht
  linarith only [ht]

/-- The direct numerical output, using the exact scale of the lazy Markov map. -/
theorem weak_core (u : B.Inputs δ) : FiniteMatrixWeakGap B.powers (1 / 200) (2 ^ 61 * δ ^ 2) := by
  intro X hx
  rw [← cost_egy]
  have h := lap_gap u X hx
  rw [Base.markov_powers, (metric d).scale', hs_scale, cost_dot,
    abs_of_pos (by norm_num : (0 : ℝ) < 10)] at h
  linarith only [h]

/-- Dyadic version, valid with no additional upper bound on the tolerance. -/
theorem weak (u : B.Inputs δ) : FiniteMatrixWeakGap B.powers (1 / 256) ((2 ^ 32 * δ) ^ 2) := by
  intro X hx
  have h := weak_core u X hx
  rw [← cost_egy] at h ⊢
  linarith only [h, cost_pos B.powers X, sq_nonneg δ]

end MIPStar.Connes.FiveSharp
