module

public import Connes.SingleVar.Sum

@[expose] public section
/-! Apply the corner estimate to softly truncated roots. Their
multiple by 4s is a subpartition with no change of support. -/
namespace MIPStar.Connes.SingleVar
open ThomGame.Analysis
open Refine (Channel cap cap_pos energy_scale)
open RootCover (subpartition root_cut cap_energy)
open Ramp (twice)
open Occupied (W)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {β s e v : ℝ}
variable {D : Fin n → CMatrix d} [NeZero d] (c : Channel U β)

theorem weighted (hd : ∀ i, 0 ≤ D i) (hu : ∑ i, D i ≤ 1) (hs : 0 < s)
    (he : ∑ i, matrixCoordinateEnergy U (CFC.sqrt (D i)) ≤ e)
    (hc : 65/64 * 1024^2 * ((4*s)^2 * e) + 65*β^2 + 4100*β ≤ (4*s)^2 * v) :
    (∑ i, (normalizedTrace (W (D i) s *
      twice c (1 - matrixSpectralCut (D i) (s^2)))).re) ≤ v := by
  have hx := subpartition hd hu (show 0 < 2*s by positivity)
  rw [show 2*(2*s)=4*s by ring,show 2*s/2=s by ring] at hx
  have ha := sum_bound c (fun i => (4*s) • cap (CFC.sqrt (D i)) s)
    (fun i => matrixSpectralCut (D i) (s^2))
    (fun i => matrixSpectralCut_isStarProjection (hd i).isSelfAdjoint.isHermitian _)
    (fun i => smul_nonneg (by positivity) (cap_pos _ _))
    (fun i => by dsimp only; rw [mul_smul_comm,←root_cut (hd i) hs.le,supported]) hx
  have hh (i : Fin n) (Y : CMatrix d) :
      (normalizedTrace ((4*s) • cap (CFC.sqrt (D i)) s * ((4*s) • cap (CFC.sqrt (D i)) s)*Y)).re =
      (4*s)^2 * (normalizedTrace (W (D i) s * Y)).re := by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_mul_assoc,normalizedTrace_real_smul,sq]
    rfl
  simp only [hh,energy_scale U (by positivity : 0 < 4*s),←Finset.mul_sum] at ha
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (4*s)^2)
  refine ha.trans (le_trans ?_ hc)
  gcongr
  exact (Finset.sum_le_sum fun i _ => cap_energy U (CFC.sqrt_nonneg (D i)) _).trans he

end
end MIPStar.Connes.SingleVar
