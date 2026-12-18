module

public import Connes.Snap.Projection
public import Connes.Padding.Fixed
public import Connes.Padding.Distance
public import Connes.ShortPad.Charge
public import Connes.GyzInterface
public import Connes.ShortPad.Residual
public import Connes.CrownMetric

@[expose] public section
/-! Reverse estimate in the short energy itself. -/
namespace MIPStar.Connes.Snap
open ThomGame.Analysis ShortBand
open Padding (Big pull pull_norm)
open ShortPad (algebra decompose residual)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]
variable {t : Data m I} (a : t.Anchor)

theorem split_energy (t : Data m I) (X Y : CMatrix m) :
    matrixChannelEnergy (short t) X ≤
      3*matrixChannelEnergy (short t) Y + 3/2*hsNorm (X-Y)^2 := by
  have hg := matrixUCP_energy_sqrt_add_le t.t.F t.t.one t.t.trace Y (X-Y)
  rw [add_sub_cancel] at hg
  have hb : matrixChannelEnergy (short t) (X-Y) ≤ hsNorm (X-Y)^2 :=
    sub_le_self _ (t.t.positive _)
  have h := hg.trans (add_le_add le_rfl (Real.sqrt_le_iff.mpr ⟨hsNorm_nonneg _,hb⟩))
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (matrixUCP_energy_nonneg t.t.F t.t.one t.t.trace _)] at hh
  have hi := Real.sq_sqrt (matrixUCP_energy_nonneg t.t.F t.t.one t.t.trace Y)
  unfold short
  linarith only [hh,hi,sq_nonneg
    (2*Real.sqrt (matrixChannelEnergy t.t.F.toLinearMap Y) - hsNorm (X-Y))]

theorem energy {Z : Big m t.S} (hz : Z ∈ algebra a) (hn : matrixOpNorm Z ≤ 1) :
    matrixChannelEnergy (short t) (pull Z) ≤ 48*t.budget := by
  have hp := project_energy a (pull_norm hn)
  have hc := (Padding.orthogonal _ _ _ (decompose a hz)).trans (residual a hn)
  have hd := pow_le_pow_left₀ (hsNorm_nonneg _) hc 2
  rw [Real.sq_sqrt (show 0 ≤ 2*t.retained + t.loss by
    linarith only [t.retained_pos,t.loss_pos])] at hd
  refine (split_energy t (pull Z) (a.project (pull Z))).trans ?_
  linarith only [hp,hd,t.price]

end
end MIPStar.Connes.Snap
