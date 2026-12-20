import Connes.Phase3Obstruction.SundialCost

/-! For measuring the distance moved, lower the shear gap to 1/136.
Flint keeps the faster 1/106 decay when testing the final energy. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open AltPort Crown Heat Thermal
set_option maxHeartbeats 790000
set_option maxRecDepth 12400
variable {d h n s : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d} {q : ℝ}
def Shift (U : Fin h → UnitaryMatrix d) (q : ℝ) :=
  ∀ X, matrixOpNorm X ≤ 1 → 1/136 * cost U X ≤ hsNorm (X-matrixLazyMarkov U X)^2 + q^2

local notation "M" => matrixLazyMarkov U

theorem sum_drop (g : Shift U q) (n : ℕ) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    hsNorm X^2 - hsNorm (heat U n X)^2 ≤
      136*(cost U X + hsNorm (X-M X)^2) + 272*n*q^2 := by
  induction n generalizing X with
  | zero =>
    rw [heat,pow_zero,Module.End.one_apply,sub_self]
    have t := cost_pos U X
    positivity
  | succ n ih =>
    have t := ih (M X) ((matrixLazyMarkov_matrixOpNorm_le U _).trans hx)
    have p := g X hx
    rw [heat,pow_succ (matrixLazyMarkov U),Module.End.mul_apply,Nat.cast_succ]
    unfold heat at t
    linarith only [strong_drop U X,t,drop U X,p]

theorem cap (g : Shift U q) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) (j : ℕ) :
    hsNorm X^2 - hsNorm (heat U j X)^2 ≤ 138*cost U X + 272*j*q^2 := by
  cases j with
  | zero =>
    rw [heat,pow_zero,Module.End.one_apply,sub_self]
    have t := cost_pos U X
    positivity
  | succ j =>
    have a := sum_drop g j (M X) ((matrixLazyMarkov_matrixOpNorm_le U X).trans hx)
    have eq : heat U (j+1) X = heat U j (M X) := by
      rw [heat,pow_succ,Module.End.mul_apply]
    rw [eq,Nat.cast_succ]
    linarith only [a,drop U X,strong_drop U X,sq_nonneg (hsNorm (X-M X)),sq_nonneg q]

theorem capAt (g : Shift U q) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1)
    (m : ℕ) (hn : n = m+m) :
    length U n X^2 ≤ 138*cost U X + 272*m*q^2 := by
  rw [hn,twice]
  exact cap g X hx m

#print axioms capAt
end MIPStar.Connes.Phase3Obstruction.Sundial
