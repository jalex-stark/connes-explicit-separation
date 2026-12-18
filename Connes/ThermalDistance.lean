module

public import Connes.ThermalStep

@[expose] public section
/-! THERMAL §2. Sum the norm loss using the true Dirichlet energy.
The first displacement is isolated to avoid an extra factor of two. -/
namespace MIPStar.Connes.Thermal
open ThomGame.Analysis Crown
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

theorem distance (g : Global U q) (hq : 0 ≤ q) {n : ℕ} (hn : n ≤ 2^21)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    hsNorm (X - heat U n X) ≤ 15*Real.sqrt (cost U X) + 2^15*q := by
  cases n with
  | zero => rw [heat,pow_zero,Module.End.one_apply,sub_self,hsNorm_zero]; positivity
  | succ n =>
    have u := (displacement U n (M X)).trans
      (sum_drop g n (M X) ((matrixLazyMarkov_matrixOpNorm_le U _).trans hx))
    have h : (n:ℝ) ≤ 2^21 := by exact_mod_cast Nat.le_of_succ_le hn
    have t := mul_le_mul_of_nonneg_right h (sq_nonneg q)
    rw [show heat U (n+1) X = heat U n (M X) by rw [heat,heat,pow_succ,Module.End.mul_apply]]
    apply (triangle X (M X) (heat U n (M X))).trans
    apply (sq_le_sq₀ (add_nonneg (hsNorm_nonneg _) (hsNorm_nonneg _)) (by positivity)).mp
    have a := sq_nonneg (200 * hsNorm (X-M X) - hsNorm (M X - heat U n (M X)))
    linarith only [u,t,strong_drop U X,a,cost_pos U X,Real.sq_sqrt (cost_pos U X),
      sq_nonneg q,mul_nonneg (Real.sqrt_nonneg (cost U X)) hq]

#print axioms distance
end MIPStar.Connes.Thermal
