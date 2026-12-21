import Connes.CrownDirichlet
import Deprecated.Connes.CrownHeat

/-! Declarations formerly in `Connes.CrownDirichlet` that no main theorem uses. -/

/-! Relative smoothing, sharpening FINITE2 §2. The error in pairing a
heat defect against a second test is a product of displacements. -/
namespace MIPStar.Connes.Crown

open AltPort
noncomputable section
variable {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d)

/-- A scaled Young inequality, with the scale free of the matrix dimension. -/
theorem movement_cross (X Y : CMatrix d) :
    2 * (metric d).dot (X - matrixLazyMarkov U X) Y ≤
      cost U X / 2^90 + 2^90 * cost U Y := by
  have a := (movement U).square (1/2^90) X Y
  rw [movement_self,movement_self] at a
  change 2 * (movement U).dot X Y ≤ _
  linarith only [a]

theorem cost_decrease (X : CMatrix d) : cost U (matrixLazyMarkov U X) ≤ cost U X := by
  rw [cost_egy,cost_egy]
  exact (finiteUCP_matrix_energy_drop U X).trans (sub_le_self _ (sq_nonneg _))

/-- Before the last polarization, sum the one-step estimate over a fixed
number of heat steps. The second test is left unchanged. -/
theorem heat_cross (n : ℕ) (X Y : CMatrix d) :
    2 * (metric d).dot (X - heat U n X) Y ≤
      n * (cost U X / 2^90 + 2^90 * cost U Y) := by
  induction n generalizing X with
  | zero =>
    rw [heat,pow_zero,Module.End.one_apply,(metric d).sub,sub_self,
      Nat.cast_zero,zero_mul,mul_zero]
  | succ n ih =>
    have m := ih (matrixLazyMarkov U X)
    have p := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (cost_decrease U X) (by norm_num : (0:ℝ) ≤ 2^90))
      (Nat.cast_nonneg n)
    have e := movement_cross U X Y
    rw [(metric d).sub] at e m
    rw [show heat U (n+1) X = heat U n (matrixLazyMarkov U X) by
      rw [heat,heat,pow_succ,Module.End.mul_apply],(metric d).sub,Nat.cast_succ]
    linarith only [m,e,p]

#print axioms heat_cross

end
end MIPStar.Connes.Crown
