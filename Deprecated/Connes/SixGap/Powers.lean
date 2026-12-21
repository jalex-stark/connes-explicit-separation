import Connes.SixGap.Powers
import Deprecated.Connes.CrownWeak

/-! Declarations formerly in `Connes.SixGap.Powers` that no main theorem uses. -/

/-!
# Lazy Markov gap for the full list of 95 powers

The reindexing is the one in CrownEnergy, applied to the literal entries
of Weighted.Six. The two estimates on the Heisenberg array and the full
five-term summation are those already established in FiveSharp.
-/

namespace MIPStar.Connes.SixGap

open Crown Crown.Grid AltPort Weighted FiveSharp Finset

noncomputable section

variable {d : ℕ} {δ : ℝ} {B : Six d}

variable [NeZero d]

/-- The dyadic weak gap used to heat the nine-generator compressor tuple. -/
theorem weak (g : B.Strong δ) :
    FiniteMatrixWeakGap B.powers (1/256) ((2^32*δ)^2) := by
  intro X hx
  have h := weak_core g X hx
  rw [← cost_egy] at h ⊢
  linarith only [h, cost_pos B.powers X, sq_nonneg δ]

end
end MIPStar.Connes.SixGap
