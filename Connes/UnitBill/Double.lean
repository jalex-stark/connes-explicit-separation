import Connes.Coinage.Row

/-! Weighted loss for the second power of the symmetric channel.
The variance at the second power is bounded by twice the variance
at the first, by squaring the displacement. -/
namespace MIPStar.Connes.UnitBill
open AltPort
open Refine (Channel cap cap_pos diagonal_bound square_majorant)
open RootCover (cap_cut cap_cap root_cut)
open Occupied (W W_pos W_le)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {β s : ℝ}
variable (c : Channel U β) {D : CMatrix d}

theorem first_weighted (hd : 0 ≤ D) (hs : 0 < s) :
    (normalizedTrace (W D s * c.symm (1 - matrixSpectralCut D (s^2)))).re ≤
      2*c.variance (cap (CFC.sqrt D) (s/2)) := by
  have h := c.weighted_loss (cap_pos (CFC.sqrt D) (s/2)) (s/2)
  rw [cap_cut (CFC.sqrt_nonneg D) hs, cap_cap (CFC.sqrt_nonneg D) hs.le, root_cut hd hs.le] at h
  exact h

end
end MIPStar.Connes.UnitBill
