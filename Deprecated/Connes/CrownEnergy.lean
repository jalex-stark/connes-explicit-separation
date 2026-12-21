import Connes.CrownEnergy
import Deprecated.Connes.CrownFive

/-! Declarations formerly in `Connes.CrownEnergy` that no main theorem uses. -/

/-! FINITE2 §2. Reindex all powers as a 95-entry tuple so the same heat
argument can be used here as for the six shears. -/

namespace MIPStar.Connes.Crown

open AltPort Grid Finset
noncomputable section
variable {d h : ℕ}

namespace Base

variable {B : Base d} {δ : ℝ}

/-- The bounded quadratic gap for the expanded tuple. -/
theorem Inputs.power_gap [NeZero d] (h : B.Inputs δ) (hd : 81920*(512*δ) ≤ 1)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    1/160 * cost B.powers X ≤ hsNorm (X - matrixLazyMarkov B.powers X)^2 + 2^27*δ := by
  have g := h.positive_gap hd X hx
  rw [markov_powers, (metric d).scale', hs_scale, cost_dot, abs_of_pos (by norm_num :
    (0 : ℝ) < 10)] at g
  linarith only [g,h.pos]

#print axioms Inputs.power_gap

end Base

end
end MIPStar.Connes.Crown
