module

public import Connes.Accel.Mixture
public import Connes.Accel.Pairing

@[expose] public section
/-! A single quadratic potential bounds the mean squared displacement of
a product of lazy steps. Consecutive steps may use different tuples.
A three-term rotation is an overrelaxed singleton lazy step. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Weighted
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {d h : ℕ}

/-- Twice the displacement pairing plus the square distance to the
initial matrix. This vanishes at the initial matrix. -/
def pot (D X : CMatrix d) : ℝ :=
  3 * hsNorm D^2 + hsNorm X^2 - 4 * (metric d).dot X D

theorem pot_start (D : CMatrix d) : pot D D = 0 := by
  rw [pot,metric_self]
  ring

theorem pot_bound (D X : CMatrix d) :
    2 * (hsNorm D^2 - (metric d).dot X D) ≤ pot D X := by
  have h := (metric d).square 1 X D
  rw [metric_self,metric_self] at h
  unfold pot
  linarith only [h]

private theorem update (D X V : CMatrix d) (r : ℝ) :
    pot D (X - r • V) = pot D X + r^2*hsNorm V^2 -
      2*r*(metric d).dot X V + 4*r*(metric d).dot V D := by
  unfold pot
  rw [← metric_self (X - r • V), (metric d).sub, (metric d).sub',
    (metric d).sub', (metric d).sub, (metric d).scale', (metric d).scale,
    (metric d).scale, (metric d).scale, (metric d).scale', (metric d).flip V X,
    metric_self, metric_self]
  ring

variable [NeZero d] [NeZero h]
private theorem cost_step (U : Fin h → UnitaryMatrix d) (X : CMatrix d) :
    hsNorm (X - matrixLazyMarkov U X)^2 ≤ cost U X := by
  rw [← cost_dot, metric_complex]
  exact matrixLazyMarkov_defect_norm_sq_le U X

theorem pot_lazy (U : Fin h → UnitaryMatrix d) (D X : CMatrix d) :
    pot D (matrixLazyMarkov U X) ≤ pot D X + 4*cost U D := by
  have t := update D X (X - matrixLazyMarkov U X) 1
  rw [one_smul,sub_sub_cancel,cost_dot] at t
  have a := (movement U).square (1/2) X D
  rw [movement_self,movement_self] at a
  change 0 ≤ (1/2:ℝ)^2 * cost U X - 2*(1/2:ℝ) *
    (metric d).dot (X - matrixLazyMarkov U X) D + cost U D at a
  linarith only [t,a,cost_step U X]

theorem pot_heat (U : Fin h → UnitaryMatrix d) (D X : CMatrix d) (n : ℕ) :
    pot D (heat U n X) ≤ pot D X + n*(4*cost U D) := by
  induction n with
  | zero => simp only [heat,pow_zero,Module.End.one_apply,Nat.cast_zero,zero_mul,add_zero,le_refl]
  | succ n ih =>
    rw [show heat U (n+1) X = matrixLazyMarkov U (heat U n X) by
      rw [heat,pow_succ',Module.End.mul_apply], Nat.cast_succ]
    linarith only [ih,pot_lazy U D (heat U n X)]

omit [NeZero d] in
private theorem rotate_step (u : UnitaryMatrix d) (X : CMatrix d) :
    rotateMap u X = X - (4/3:ℝ) • (X - matrixLazyMarkov (fun _ : Fin 1 => u) X) := by
  rw [rotate_eq,matrixLazyMarkov_apply]
  simp only [lazyMarkovWeight,Fin.sum_univ_one,Nat.cast_one,Complex.coe_smul,act]
  module

theorem pot_rotate (u : UnitaryMatrix d) (D X : CMatrix d) :
    pot D (rotateMap u X) ≤ pot D X + 2*disp u D^2 := by
  let U := fun _ : Fin 1 => u
  have t := update D X (X - matrixLazyMarkov U X) (4/3)
  rw [← rotate_step u X,cost_dot] at t
  have a := (movement U).square (1/3) X D
  rw [movement_self,movement_self] at a
  change 0 ≤ (1/3:ℝ)^2 * cost U X - 2*(1/3:ℝ) *
    (metric d).dot (X - matrixLazyMarkov U X) D + cost U D at a
  have q : 4 * cost U D = disp u D^2 := by
    simpa only [U,Fin.sum_univ_one,Nat.cast_one,mul_one] using (cost_sum U D).symm
  linarith only [t,a,cost_step U X,q]

#print axioms pot_heat
#print axioms pot_rotate
end
end MIPStar.Connes.Accel
