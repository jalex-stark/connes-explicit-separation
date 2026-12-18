module

public import Connes.RootCover.Half
public import Connes.Refine.Scaled

@[expose] public section
/-!
# A variance estimate using square roots

Scale each softly thresholded root by twice the level. The resulting
family is a subpartition, so the total channel error does not depend
on its cardinality.
-/
namespace MIPStar.Connes.RootCover

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d : ℕ}
open Refine (cap cap_pos)
variable {h n : ℕ} {V : Fin h → UnitaryMatrix d} {s t w γ β e : ℝ}
variable {D F P Q : Fin n → CMatrix d}

theorem subpartition (hd : ∀ i, 0 ≤ D i) (hu : ∑ i, D i ≤ 1) (hs : 0 < s) :
    ∑ i, (2*s) • cap (CFC.sqrt (D i)) (s/2) ≤ 1 := by
  refine le_trans (Finset.sum_le_sum ?_) hu
  intro i _
  have h := smul_le_smul_of_nonneg_left (cap_bound (CFC.sqrt_nonneg (D i)) hs)
    (by positivity : 0 ≤ 2*s)
  rwa [smul_smul,mul_inv_cancel₀ (by positivity : 2*s ≠ 0),one_smul,
    CFC.sqrt_mul_sqrt_self _ (hd i)] at h

variable [NeZero d] (c : Refine.Channel V β)

theorem variance (hd : ∀ i, 0 ≤ D i) (hu : ∑ i, D i ≤ 1) (hs : 0 < s)
    (he : ∑ i, matrixCoordinateEnergy V (CFC.sqrt (D i)) ≤ e)
    (hc : 2*1024^2 * ((2*s)^2 * e) + 2*β^2 + 2*((1024+1)*β) ≤
      (2*s)^2 * (γ*w/16)) :
    ∑ i, c.variance (cap (CFC.sqrt (D i)) (s/2)) ≤ γ*w/16 := by
  have ha := c.variance_sum _ (fun i => smul_nonneg (by positivity : 0 ≤ 2*s) (cap_pos _ _))
    (subpartition hd hu hs)
  simp only [c.variance_scale, Refine.energy_scale V (by positivity : 0 < 2*s),
    ←Finset.mul_sum] at ha
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*s)^2)
  refine ha.trans (le_trans ?_ hc)
  gcongr
  exact (Finset.sum_le_sum fun i _ => cap_energy V (CFC.sqrt_nonneg (D i)) _).trans he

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
