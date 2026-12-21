import Connes.RootCover.Variance
import Deprecated.Connes.RootCover.Half

/-! Declarations formerly in `Connes.RootCover.Variance` that no main theorem uses. -/

/-!
# A variance estimate using square roots

Scale each softly thresholded root by twice the level. The resulting
family is a subpartition, so the total channel error does not depend
on its cardinality.
-/
namespace MIPStar.Connes.RootCover

open AltPort
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d : ℕ}
open Refine (cap cap_pos)
variable {h n : ℕ} {V : Fin h → UnitaryMatrix d} {s t w γ β e : ℝ}
variable {D F P Q : Fin n → CMatrix d}

variable [NeZero d] (c : Refine.Channel V β)

omit [NeZero d] in
theorem missing_energy (hd : ∀ i, 0 ≤ D i) (hs : 0 < s)
    (hv : ∑ i, c.variance (cap (CFC.sqrt (D i)) (s/2)) ≤ γ*w/16)
    (hw : 0 < w) (ht : t ≤ 1-w)
    (hp : ∀ i, P i = matrixSpectralCut (c.symm (matrixSpectralCut (D i) (s^2))) t) :
    ∑ i, hsNorm ((1-P i)*cap (CFC.sqrt (D i)) s)^2 ≤ γ/8 := by
  apply le_of_mul_le_mul_left _ hw
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ i, 2 * c.variance (cap (CFC.sqrt (D i)) (s/2))) ?_ ?_
  · apply Finset.sum_le_sum
    intro i _
    have h := c.cap_loss (cap_pos (CFC.sqrt (D i)) (s/2)) (s/2) ht
    rw [cap_cut (CFC.sqrt_nonneg (D i)) hs, cap_cap (CFC.sqrt_nonneg (D i)) hs.le,
      root_cut (hd i) hs.le,←hp i] at h
    exact h
  rw [← Finset.mul_sum]
  linarith only [hv]

end
end MIPStar.Connes.RootCover
