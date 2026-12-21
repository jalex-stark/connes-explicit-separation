import Deprecated.Connes.Phase3Obstruction.BriskShear
import Connes.Phase3Obstruction.BriskLamp

/-! The translated trajectories need only the first half of their
heat prices, via Hinge.spent and Heat.twice. -/
namespace MIPStar.Connes.Phase3Obstruction.Brisk
open AltPort Crown Weighted Hinge Heat Accel Finset
open Positive (lampCost lampCostPos)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {Y : CMatrix d}

theorem movedForm (hn : n = 50000) (hp : 0 ≤ Y) (hu : Y ≤ 1) (B : Base d) (i : Fin 4) :
    length B.powers n (act (out B i) Y)^2 ≤
      60*cost B.powers (act (out B i) Y) + 58805504*Aggregate.slotPrice B n (.inr (.inl i)) Y := by
  let X := act (out B i) Y
  let fee (t : ℕ) := lampCost B (heat B.powers t X)
  let f (t : ℕ) := 712*Real.sqrt (fee t)
  let j := n/2-1
  have hx : 0 ≤ X := (sound_act (out B i)).pos hp
  have ux : X ≤ 1 := (sound_act (out B i)).le_one hu
  have g : Sharp.Fees B.powers X (j+1) f := fun t _ =>
    ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _), Sharp.lampCostGap B
      ((sound_heat B.powers t).pos hx) ((sound_heat B.powers t).le_one ux)⟩
  have e (t : ℕ) : (f t)^2 = (712:ℝ)^2 * fee t := by
    have p : 0 ≤ fee t := lampCostPos B ((sound_heat B.powers t).pos hx)
    unfold f; rw [mul_pow,Real.sq_sqrt p]
  have v : Aggregate.slotPrice B n (.inr (.inl i)) Y = ∑ t ∈ range (j+1), fee t := by
    rw [Aggregate.slotMove,←show n/2 = j+1 by unfold j; omega,←Fin.sum_univ_eq_sum_range fee]
    simp only [fee,X,probeAt,Aggregate.halfTime,pow_zero,Module.End.mul_apply,Module.End.one_apply]
  have u := Sharp.spent g
  simp only [e,←mul_sum] at u
  rw [v,show n = (j+1)+(j+1) by unfold j; omega,twice]
  linarith only [u,cost_pos B.powers (heat B.powers (j+1) X),
    sq_nonneg (hsNorm (heat B.powers (j+1) X -
      matrixLazyMarkov B.powers (heat B.powers (j+1) X)))]

#print axioms movedForm
end MIPStar.Connes.Phase3Obstruction.Brisk
