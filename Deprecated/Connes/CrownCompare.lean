import Connes.CrownCompare
import Deprecated.Connes.CrownEnergy

/-! Declarations formerly in `Connes.CrownCompare` that no main theorem uses. -/

/-! FINITE2 §2. Compare the two auxiliary Markov energies with the energy
of the original tuple. We use a crude factor six for the expanded tuple. -/

namespace MIPStar.Connes.Crown.Base

open ConnesSeven AltPort Grid Finset
noncomputable section
variable {d : ℕ} (B : Base d) (X : CMatrix d)

/-- Single inequality for the three terms in the smoothing distance estimate. -/
theorem weighted_distance :
    46 * Real.sqrt (cost B.powers X) + 46 * Real.sqrt (cost B.shears X) + disp B.r X ≤
    1024 * Real.sqrt (cost B.G X) := by
  have g := B.split_cost X
  have p := B.powers_le X
  rw [cost_sum] at p
  norm_num at p
  have u := B.shears_le X
  have h := cost_pos B.H X
  have a := cost_pos B.powers X
  have b := cost_pos B.shears X
  have c := Real.sq_sqrt (cost_pos B.G X)
  have t := sq_nonneg (disp B.r X)
  have hr : disp B.r X ≤ 6 * Real.sqrt (cost B.G X) := by
    apply (sq_le_sq₀ (disp_pos _ _) (by positivity)).mp
    linarith only [c,g,u,h,b]
  have hp : Real.sqrt (cost B.powers X) ≤ 15 * Real.sqrt (cost B.G X) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [g,c,p,h,u,b,t]⟩
  have ht : Real.sqrt (cost B.shears X) ≤ 6 * Real.sqrt (cost B.G X) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by linarith only [g,c,h,u,t]⟩
  linarith only [hp,ht,hr,Real.sqrt_nonneg (cost B.G X)]

#print axioms weighted_distance

end
end MIPStar.Connes.Crown.Base
