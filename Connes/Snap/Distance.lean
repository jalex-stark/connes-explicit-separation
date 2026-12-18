module

public import Connes.Snap.Projection
public import Connes.Padding.Fixed
public import Connes.Padding.Distance
public import Connes.ShortPad.Charge
public import Connes.GyzInterface
public import Connes.ShortPad.Residual
public import Connes.CrownMetric

@[expose] public section
/-! Lift the actual input and project to the enlarged algebra. -/
namespace MIPStar.Connes.Snap

open ShortPad (unit algebra crop_unit unit_mem extra extra_sum)
open Padding (size size_pos Column Big slot gram full away L basic lift pull push crop pull_lift
  lift_mul lift_star lift_proj small lift_norm pull_norm original lift_trace lift_hs cross split pull_error)
open Bands (mass subtract)
open Matrix ThomGame.Analysis ShortBand Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]
variable {t : Data m I} (a : t.Anchor)

theorem candidate {X : CMatrix m} (hx : matrixOpNorm X ≤ 1) :
    ∃ Y ∈ algebra a, rectHSNorm m (lift X-Y)^2 ≤ 8*matrixChannelEnergy (short t) X + 48*t.retained + 2*t.loss := by
  obtain ⟨z,hz,hc⟩ := a.pieces hx
  let Y := ∑ i, ∑ j, z i j • unit a i j
  have hp : pull Y = a.project X := by
    simp only [Y,hz,map_sum,map_smul,crop_unit]
  have he : Y - lift (pull Y) = ∑ i, ∑ j, z i j • extra a i j := by
    rw [hp,hz]
    simp only [Y,extra,map_sum,map_smul,smul_sub,sum_sub_distrib]
  have hd := split (Y - lift X)
  rw [map_sub,pull_lift,map_sub,sub_sub_sub_cancel_right,he,hp,hsNorm_sub_comm] at hd
  refine ⟨Y,?_,?_⟩
  · exact (algebra a).toSubmodule.sum_mem (fun i _ =>
      (algebra a).toSubmodule.sum_mem (fun j _ =>
        (algebra a).toSubmodule.smul_mem _ (unit_mem a i j)))
  rw [rectHSNorm_sub_comm]
  linarith only [hd,extra_sum a z hc,projection a hx]

theorem distance {X : CMatrix m} (hx : matrixOpNorm X ≤ 1) :
    ∃ Z ∈ algebra a, matrixOpNorm Z ≤ 1 ∧
      rectHSNorm m (lift X-Z) ≤ Real.sqrt (8*matrixChannelEnergy (short t) X + 64*t.budget) := by
  letI : NeZero (size m t.S) := size_pos
  obtain ⟨Y,hy,he⟩ := candidate a hx
  refine ⟨_,matrixTraceProjection_mem (algebra a) (lift X),
    (matrixTraceProjection_matrixOpNorm_le _ _).trans
      (lift_norm hx),
    (Padding.nearest _ _ _ hy).trans ?_⟩
  apply Real.le_sqrt_of_sq_le
  linarith only [he,t.price,t.retained_pos,t.loss_pos]

end
end MIPStar.Connes.Snap
