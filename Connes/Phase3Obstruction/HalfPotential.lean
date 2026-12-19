import Connes.Phase3Obstruction.ModelPanel

/-!
A refinement of Accel.Potential. Include the current Dirichlet
energy in the potential except at the initial point of a segment.
At all later steps its drop pays the squared residual. Consequently
the price is 2n+2 times the energy at D, even for arbitrary X.
-/
namespace MIPStar.Connes.Phase3Obstruction.Model
open AltPort Crown Weighted Accel
set_option maxHeartbeats 760000

variable {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d) (D X : CMatrix d)
local notation "M" => matrixLazyMarkov U

theorem update :
    pot D (M X) = pot D X + hsNorm (X-M X)^2 - 2*cost U X +
      4*(metric d).dot (X-M X) D := by
  rw [pot,pot,←cost_dot,←metric_self (X-M X),Form.sub,Form.sub',Form.sub',
    Form.sub,metric_self,metric_self, (metric d).flip (M X) X]
  ring

theorem first :
    pot D (M X) + cost U (M X) ≤ pot D X + 4*cost U D := by
  have a := (movement U).square (1/2) X D
  rw [movement_self,movement_self] at a
  change 0 ≤ (1/2:ℝ)^2 * cost U X - 2*(1/2:ℝ) *
    (metric d).dot (X - M X) D + cost U D at a
  linarith only [update U D X,a,Thermal.strong_drop U X,sq_nonneg (hsNorm (M X-M (M X)))]

theorem rest :
    pot D (M X) + cost U (M X) ≤ pot D X + cost U X + 2*cost U D := by
  have a := (movement U).square 1 X D
  rw [movement_self,movement_self] at a
  change 0 ≤ (1:ℝ)^2 * cost U X - 2*(1:ℝ) *
    (metric d).dot (X - M X) D + cost U D at a
  linarith only [update U D X,a,Thermal.strong_drop U X,sq_nonneg (hsNorm (M X-M (M X)))]

theorem heatCost (n : ℕ) :
    pot D (heat U n X) ≤ pot D X + 2*((n:ℝ)+1)*cost U D := by
  have b (j : ℕ) : pot D (heat U (j+1) X) + cost U (heat U (j+1) X) ≤
      pot D X + 2*((j:ℝ)+2)*cost U D := by
    induction j with
    | zero =>
      rw [heat,pow_one,Nat.cast_zero]
      linarith only [first U D X]
    | succ j ih =>
      rw [show heat U (j+1+1) X = M (heat U (j+1) X) by rw [heat,pow_succ',Module.End.mul_apply],
        Nat.cast_succ]
      linarith only [ih,rest U D (heat U (j+1) X)]
  cases n with
  | zero =>
    rw [heat,pow_zero,Module.End.one_apply,Nat.cast_zero]
    linarith only [cost_pos U D]
  | succ j =>
    rw [Nat.cast_succ]
    linarith only [b j,cost_pos U (heat U (j+1) X)]

#print axioms heatCost
end MIPStar.Connes.Phase3Obstruction.Model
