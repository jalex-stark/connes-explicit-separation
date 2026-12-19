import Connes.Phase3Obstruction.AngleSum

/-!
Charge the off-diagonal panels, the five direct order tests and
three central tests. Evaluated on a positive contraction this
controls the pointwise gap of the five lamp averages.
-/
namespace MIPStar.Connes.Phase3Obstruction.Central
open AltPort Crown Crown.Grid Weighted FiveSharp Accel ConnesSeven Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
variable {d : ℕ} {X : CMatrix d} (B : Base d)

def centerTest (a b : Fin 5) : Charge d := price (ck (B.H a) (B.H b)) 1
def axisTest (a : Fin 5) : Charge d := price ((B.H a)^19) 1

def priceLamp : Charge d :=
  (1/262144 : ℝ) • ((8:ℝ) • off (panel B) +
    (3:ℝ) • axes (axisTest B) + (62:ℝ) • corners (centerTest B))

theorem evalLamp (X : CMatrix d) : priceLamp B X =
    (1/262144 : ℝ) * (8 * off (fun i j => panel B i j X) +
      3 * axes (fun i => axisTest B i X) + 62 * corners (fun i j => centerTest B i j X)) := by
  simp only [priceLamp,off,axes,corners,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

theorem axesPos (hp : 0 ≤ X) : 0 ≤ axes (fun i => axisTest B i X) := by
  unfold axes axisTest
  repeat' first | exact price_nonneg _ _ hp | apply add_nonneg

theorem cornersPos (hp : 0 ≤ X) : 0 ≤ corners (fun i j => centerTest B i j X) := by
  unfold corners centerTest
  repeat' first | exact price_nonneg _ _ hp | apply add_nonneg

theorem posLamp (hp : 0 ≤ X) : 0 ≤ priceLamp B X := by
  rw [evalLamp]
  linarith only [offPos _ (panel_pos B hp),axesPos B hp,cornersPos B hp]

theorem gapLamp [NeZero d] (hp : 0 ≤ X) (hu : X ≤ 1) :
    Accel.Gap B.powers (512 * Real.sqrt (priceLamp B X)) X := by
  let v (a b : Fin 5) := panel B a b X
  let w (a b : Fin 5) := centerTest B a b X
  let p (a : Fin 5) := axisTest B a X
  have pv (a b : Fin 5) : 0 ≤ v a b := panel_pos B hp a b
  have k (a b : Fin 5) :
      Accel.cube (rows (allowance B a b X)) ≤ (Real.sqrt (4*v a b))^2 := by
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) (pv a b))]
    change (avg fun i => avg fun j => avg fun k => avg fun n =>
      4*lane B a b i j k n X) ≤ _
    simp only [avg_mul]
    exact (congrArg (fun x : ℝ => 4*x) (eval_panel B a b X).symm).le
  have h : 1/20 * (metric d).dot X (B.lap X) ≤ (metric d).dot (B.lap X) (B.lap X) +
      100 * (8*off v + 3*axes p + 62*corners w) := by
    apply sumAngles (metric d) X (fun i => loss (B.H i) X) v w p
      (offPos _ pv) (cornersPos B hp) (axesPos B hp) (fun _ => Skew.nonneg _ X)
    · intro i j
      have t := Transfer.three (mean_shift B hp hu i j) (k i j)
      rw [Real.sq_sqrt (mul_nonneg (by norm_num) (pv i j))] at t
      dsimp only [Skew.factor] at t ⊢
      have m := crossPrice (B.H i) (B.H j) hp hu
      change _ ≤ 1296*w i j at m
      refine ⟨?_,?_,?_⟩
      · linarith only [t.1]
      · linarith only [t.2.1]
      · linarith only [t.2.2,m]
    · intro i
      have m := drift ((B.H i)^19) hp hu
      change _ ≤ 4*p i at m
      linarith only [oneAxis (B.H i) X,m]
  rw [metric_self,Base.markov_powers,(metric d).scale',hs_scale,cost_dot,
    abs_of_pos (by norm_num : (0:ℝ) < 10)] at h
  rw [Accel.Gap,mul_pow,Real.sq_sqrt (posLamp B hp),evalLamp]
  dsimp only [v,w,p] at h
  linarith only [h]

#print axioms gapLamp
end
end MIPStar.Connes.Phase3Obstruction.Central
