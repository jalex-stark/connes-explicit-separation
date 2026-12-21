import Connes.ThermalStep

/-! THERMAL §2. Sum the norm loss using the true Dirichlet energy.
The first displacement is isolated to avoid an extra factor of two. -/
namespace MIPStar.Connes.Thermal
open AltPort Crown
open Accel (Global)

variable {d h : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d} {q : ℝ}

local notation "M" => matrixLazyMarkov U

theorem sum_drop (g : Global U q) (n : ℕ) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    hsNorm X^2 - hsNorm (heat U n X)^2 ≤
      200*(cost U X + hsNorm (X-M X)^2) + 400*n*q^2 := by
  induction n generalizing X with
  | zero =>
    rw [heat,pow_zero,Module.End.one_apply,sub_self]
    have t := cost_pos U X
    positivity
  | succ n ih =>
    have t := ih (M X) ((matrixLazyMarkov_matrixOpNorm_le U _).trans hx)
    have p := g X hx
    unfold Accel.Gap at p
    rw [heat,pow_succ (matrixLazyMarkov U),Module.End.mul_apply,Nat.cast_succ]
    unfold heat at t
    linarith only [strong_drop U X,t,drop U X,p]

end MIPStar.Connes.Thermal
