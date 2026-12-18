module

public import Connes.CrownCompare
public import Connes.GyzInterface

@[expose] public section
/-! FINITE2 §2. Compatibility with the finite input to the GYZ heat construction. -/
namespace MIPStar.Connes.Crown

open ThomGame.Analysis
noncomputable section
variable {d h : ℕ}

/-- The displacement convention for the lazy channel agrees definitionally
after replacing each norm of a conjugation difference by a commutator. -/
theorem cost_egy (U : Fin h → UnitaryMatrix d) (X : CMatrix d) :
    cost U X = matrixCoordinateEnergy U X := by
  simp only [cost, disp_eq, matrixCoordinateEnergy]

theorem Base.Inputs.weak [NeZero d] {δ : ℝ} {B : Base d}
    (u : B.Inputs δ) (hs : 81920*(512*δ) ≤ 1) :
    FiniteMatrixWeakGap B.powers (1/160) (2^27*δ) := by
  intro X hx
  rw [← cost_egy]
  exact u.power_gap hs X hx

#print axioms Base.Inputs.weak

end
end MIPStar.Connes.Crown
