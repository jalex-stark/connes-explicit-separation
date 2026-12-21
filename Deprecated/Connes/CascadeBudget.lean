import Connes.CascadeBudget
import Deprecated.Connes.Accel.Six

/-! Declarations formerly in `Connes.CascadeBudget` that no main theorem uses. -/

/-! CASCADE §1. Joint control of the rotation, lamp and shear
costs. The factor 16 is larger than the square root of 7 times 36. -/
namespace MIPStar.Connes.Cascade

open AltPort Crown

variable {d : ℕ}

theorem six (B : Weighted.Six d) (X : CMatrix d) :
    30*Real.sqrt (cost B.powers X) + 30*Real.sqrt (cost B.shears X) + disp B.r X ≤
      486*Real.sqrt (cost B.G X) ∧
    Real.sqrt (cost B.powers X) + 30*Real.sqrt (cost B.shears X) + disp B.r X ≤
      200*Real.sqrt (cost B.G X) := by
  have p := SixGap.powers_le B X
  rw [cost_sum] at p
  norm_num at p
  exact joint (cost_pos _ _) (cost_pos _ _) (cost_pos _ _) (cost_pos _ _)
    (SixGap.split_cost B X) p (SixGap.shears_le B X)

#print axioms six
end MIPStar.Connes.Cascade
