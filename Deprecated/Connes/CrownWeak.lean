import Connes.CrownWeak
import Deprecated.Connes.CrownCompare

/-! Declarations formerly in `Connes.CrownWeak` that no main theorem uses. -/

/-! FINITE2 §2. Compatibility with the finite input to the GYZ heat construction. -/
namespace MIPStar.Connes.Crown

open AltPort
noncomputable section
variable {d h : ℕ}

theorem Base.Inputs.weak [NeZero d] {δ : ℝ} {B : Base d}
    (u : B.Inputs δ) (hs : 81920*(512*δ) ≤ 1) :
    FiniteMatrixWeakGap B.powers (1/160) (2^27*δ) := by
  intro X hx
  rw [← cost_egy]
  exact u.power_gap hs X hx

#print axioms Base.Inputs.weak

end
end MIPStar.Connes.Crown
