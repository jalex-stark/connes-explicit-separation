module

public import Connes.Coinage.Row

@[expose] public section
/-! Weighted loss for the second power of the symmetric channel.
The variance at the second power is bounded by twice the variance
at the first, by squaring the displacement. -/
namespace MIPStar.Connes.UnitBill
open ThomGame.Analysis
open Refine (Channel cap cap_pos diagonal_bound square_majorant)
open RootCover (cap_cut cap_cap root_cut)
open Occupied (W W_pos W_le)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {β s : ℝ}
variable (c : Channel U β) {D : CMatrix d}

theorem variance (hd : 0 ≤ D) :
    (normalizedTrace (D*D)).re - (normalizedTrace (D*c.symm (c.symm D))).re ≤
      2*c.variance D := by
  have hh := sq_nonneg (hsNorm (D - c.symm D))
  rw [hsNorm_sub_sq_selfAdjoint hd.isSelfAdjoint (c.symm_pos hd).isSelfAdjoint] at hh
  rw [c.symm_flip, Channel.variance]
  linarith only [hh]

theorem repeat_loss (hd : 0 ≤ D) (s : ℝ) :
    (normalizedTrace (cap D s * cap D s * c.symm (c.symm (1-matrixSpectralCut D s)))).re ≤
      4*c.variance D := by
  have hh := hd.isSelfAdjoint.isHermitian
  have h := diagonal_bound (A := c.symm (c.symm (D * D))) (B := c.symm (c.symm D))
    (Y := c.symm (c.symm (1 - matrixSpectralCut D s))) hh (fun x => (max (x - s) 0)^2)
    fun x => by
      have he := c.symm_mono (c.symm_mono (square_majorant hh s x))
      rw [← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul] at he
      simp only [map_add,map_sub,map_smul,c.symm_one] at he
      rw [Complex.coe_smul,Complex.coe_smul,Complex.coe_smul] at he
      rw [map_sub,c.symm_one,map_sub,c.symm_one]
      exact he
  rw [cfc_pow (fun x : ℝ => max (x - s) 0) 2 D (D.finite_real_spectrum.continuousOn _),
    sq,c.symm_trace,c.symm_trace] at h
  unfold cap
  linarith only [h,variance c hd]

theorem first_weighted (hd : 0 ≤ D) (hs : 0 < s) :
    (normalizedTrace (W D s * c.symm (1 - matrixSpectralCut D (s^2)))).re ≤
      2*c.variance (cap (CFC.sqrt D) (s/2)) := by
  have h := c.weighted_loss (cap_pos (CFC.sqrt D) (s/2)) (s/2)
  rw [cap_cut (CFC.sqrt_nonneg D) hs, cap_cap (CFC.sqrt_nonneg D) hs.le, root_cut hd hs.le] at h
  exact h

theorem second_weighted (hd : 0 ≤ D) (hs : 0 < s) :
    (normalizedTrace (W D s * c.symm (c.symm (1 - matrixSpectralCut D (s^2))))).re ≤
      4*c.variance (cap (CFC.sqrt D) (s/2)) := by
  have h := repeat_loss c (cap_pos (CFC.sqrt D) (s/2)) (s/2)
  rw [cap_cut (CFC.sqrt_nonneg D) hs, cap_cap (CFC.sqrt_nonneg D) hs.le, root_cut hd hs.le] at h
  exact h

end
end MIPStar.Connes.UnitBill
