import Connes.Phase3Obstruction.TangentSum
import Connes.Phase3Obstruction.TangentCross

/-!
Charge the off-diagonal panels, the five direct order tests and
three central tests. Evaluated on a positive contraction this
controls the pointwise gap of the five lamp averages.
-/
namespace MIPStar.Connes.Phase3Obstruction.Tangent
open Positive (drift priceLamp evalLamp posLamp lampCost lampCostEq)
open AltPort Crown Crown.Grid Weighted FiveSharp Accel ConnesSeven Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
variable {d : ℕ} {X : CMatrix d} (B : Base d)

open Central (axisTest centerTest axes corners axesPos cornersPos)

theorem gapLamp [NeZero d] (hp : 0 ≤ X) (hu : X ≤ 1) :
    cost B.powers X / 58 ≤ hsNorm (X - matrixLazyMarkov B.powers X)^2 +
      (303*Real.sqrt (priceLamp B X))^2 := by
  let v (a b : Fin 5) := panel B a b X
  let w (a b : Fin 5) := centerTest B a b X
  let p (a : Fin 5) := axisTest B a X
  have pv (a b : Fin 5) : 0 ≤ v a b := panel_pos B hp a b
  have h : 10/58 * (metric d).dot X (B.lap X) ≤ (metric d).dot (B.lap X) (B.lap X) +
      35 * (off v + 2*axes p + 31*corners w) := by
    apply sumAngles (metric d) X (fun i => loss (B.H i) X) v w p
      (offPos _ pv) (cornersPos B hp) (axesPos B hp) (fun _ => Skew.nonneg _ X)
    · intro i j
      have t := three B i j hp hu
      dsimp only at t ⊢
      have m := cross (B.H i) (B.H j) hp hu
      change _ ≤ 162*w i j at m
      refine ⟨?_,?_,?_⟩
      · linarith only [t.1]
      · linarith only [t.2.1]
      · linarith only [t.2.2,m]
    · intro i
      have m := drift ((B.H i)^19) hp hu
      change _ ≤ 2*p i at m
      linarith only [oneAxis (B.H i) X,m]
  rw [metric_self,Base.markov_powers,(metric d).scale',hs_scale,cost_dot,
    abs_of_pos (by norm_num : (0:ℝ) < 10)] at h
  rw [mul_pow,Real.sq_sqrt (posLamp B hp),evalLamp]
  dsimp only [v,w,p] at h
  have nn := posLamp B hp
  rw [evalLamp] at nn
  linarith only [h,nn]

theorem lampCostGap [NeZero d] (hp : 0 ≤ X) (hu : X ≤ 1) :
    cost B.powers X / 58 ≤ hsNorm (X - matrixLazyMarkov B.powers X)^2 +
      (303*Real.sqrt (lampCost B X))^2 := by
  rw [lampCostEq]
  exact gapLamp B hp hu

#print axioms lampCostGap
end
end MIPStar.Connes.Phase3Obstruction.Tangent
