import Connes.MatrixSupport.Units
import Connes.MatrixSupport.Rectangles
import Connes.MatrixSupport.Trace
import Connes.Snap.Matrix
import Connes.Snap.Sum

/-!
# Project directly onto the approximate matrix units

The forward error uses only the energy of the actual test on the
short channel. The reverse bound uses only the prices of the blocks.
-/
namespace MIPStar.Connes.Snap
open MIPStar.Connes.MatrixSupport
open AltPort ShortBand Finset
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]
variable {t : Data m I} (a : t.Anchor) {X : CMatrix m}

theorem project_energy (hx : matrixOpNorm X ≤ 1) :
    matrixChannelEnergy (short t) (a.project X) ≤ 15*t.retained := by
  obtain ⟨z,hz,hc⟩ := a.pieces hx
  let Y i j := z i j • a.entry i j
  have hy (i j) : Y i j ∈ matrixRectangleSubmodule (t.block i) (t.block j) :=
    Submodule.smul_mem _ _ (a.support i j)
  have he (i j) : matrixChannelEnergy (short t) (Y i j) ≤
      15/2 * ((t.rad i + t.rad j)*hsNorm (Y i j)^2) := by
    unfold Y
    rw [scale,hsNorm_smul,mul_pow]
    exact (mul_le_mul_of_nonneg_left (a.energy i j) (sq_nonneg ‖z i j‖)).trans_eq (by ring)
  rw [hz,sum_energy t Y hy]
  apply (sum_le_sum (fun i _ => sum_le_sum (fun j _ => he i j))).trans
  simp only [← Finset.mul_sum]
  unfold Y
  linarith only [hc]

theorem internal (hx : matrixOpNorm X ≤ 1) :
    hsNorm (t.sub*X*t.sub - a.project X)^2 ≤
      8*matrixChannelEnergy (short t) X + 40*t.retained := by
  let Y := fun i j => t.box X i j - a.project (t.box X i j)
  have hX (i j) : t.box X i j ∈ matrixRectangleSubmodule (t.block i) (t.block j) :=
    ⟨t.left _ _ _,t.right _ _ _⟩
  have h (i j : t.S) : Y i j ∈ matrixRectangleSubmodule (t.block i) (t.block j) :=
    Submodule.sub_mem _ (hX i j)
      (matrixUnitSpan_projection_invariant t.block a.entry t.proj t.orth a.support i j _ (hX i j))
  have hs : t.sub*X*t.sub - a.project X = ∑ i, ∑ j, Y i j := by
    rw [← a.compress X,Data.Anchor.boxes]
    simp only [map_sum,Y,sum_sub_distrib]
  rw [hs,matrixRectangles_sum_hsNorm_sq t.block t.block Y t.proj t.proj t.orth t.orth
    (fun i j => (h i j).1) (fun i j => (h i j).2)]
  have hi (i j : t.S) : hsNorm (Y i j)^2 ≤
      8*matrixChannelEnergy (short t) (t.box X i j) +
        20*((t.rad i + t.rad j)*hsNorm (t.box X i j)^2) := by
    unfold Y
    rw [a.restricted X i j,← mul_assoc]
    exact line (t.band i j) (max_le (t.small i) (t.small j))
      (add_nonneg (t.rad_pos i).le (t.rad_pos j).le) (a.support i j).1 (a.support i j).2
      (a.nonzero i j) (a.energy i j) _ (t.left _ _ _) (t.right _ _ _)
  have hh := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => hi i j
  simp only [sum_add_distrib,← Finset.mul_sum] at hh
  have hk := corner t X
  rw [Data.Anchor.boxes,sum_energy t (t.box X) hX] at hk
  linarith only [hh,hk,t.weighted_sum hx]

theorem projection (hx : matrixOpNorm X ≤ 1) :
    hsNorm (X - a.project X)^2 ≤
      8*matrixChannelEnergy (short t) X + 40*t.retained + 2*t.loss := by
  have h : a.project X ∈ matrixRectangleSubmodule t.sub t.sub :=
    matrixUnitSpan_le_rectangle_sum t.block a.entry t.proj t.orth a.support
      (matrixSubmoduleTraceProjection_mem _ X)
  rw [Data.Anchor.pythagoras t.sub _ _ t.sub_proj h.1 h.2,add_comm]
  exact add_le_add (internal a hx) (matrixProjection_compression_loss_sq _ _ t.sub_proj hx)

end
end MIPStar.Connes.Snap
