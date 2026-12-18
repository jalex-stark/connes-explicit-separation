module

public import Connes.CascadeIterate
public import Connes.FiveSharp.Five
public import Connes.ShearSharp.Final
public import Connes.SixChannel

@[expose] public section
/-! THERMAL §1. A one-step inequality with both squared defects.
The contraction obtained after any number of lazy steps is firm. -/
namespace MIPStar.Connes.Thermal

open ThomGame.Analysis Crown

variable {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d)

local notation "M" => matrixLazyMarkov U

theorem firm (X : CMatrix d) : hsNorm (M X)^2 ≤ (metric d).dot X (M X) := by
  have t := matrixLazyMarkov_defect_norm_sq_le U X
  rw [← metric_complex,← metric_self,Form.sub,Form.sub',Form.sub',
    (metric d).flip (M X) X] at t
  rw [← metric_self]
  linarith only [t]

omit [NeZero h] in
theorem adj (X Y : CMatrix d) : (metric d).dot (M X) Y = (metric d).dot X (M Y) := by
  rw [metric_complex,metric_complex,matrixLazyMarkov_pairing]

theorem strong_drop (X : CMatrix d) :
    cost U (M X) + hsNorm (X-M X)^2 + hsNorm (M X - M (M X))^2 ≤ cost U X := by
  have k := firm U (X-M X)
  rw [map_sub, Form.sub, Form.sub', Form.sub', ← adj U X (M X)] at k
  rw [← cost_dot, ← cost_dot,← metric_self (X - M X), Form.sub, Form.sub',
    Form.sub',Form.sub',(metric d).flip (M X) X]
  linarith only [k]

theorem firm_power (n : ℕ) (X : CMatrix d) :
    hsNorm (heat U n X)^2 ≤ (metric d).dot X (heat U n X) := by
  induction n using Nat.twoStepInduction generalizing X with
  | zero => rw [heat,pow_zero,Module.End.one_apply,metric_self]
  | one => simpa only [heat,pow_one] using firm U X
  | more n ih _ =>
    have k := ih (M X)
    have eq : heat U (n+2) X = M (heat U n (M X)) := by
      rw [heat,pow_succ',Module.End.mul_apply,pow_succ,Module.End.mul_apply]
    rw [eq,← adj]
    exact (pow_le_pow_left₀ (hsNorm_nonneg _) (matrixLazyMarkov_hsNorm_le U _) 2).trans k

theorem displacement (n : ℕ) (X : CMatrix d) :
    hsNorm (X - heat U n X)^2 ≤ hsNorm X^2 - hsNorm (heat U n X)^2 := by
  have k := firm_power U n X
  rw [← metric_self (X - heat U n X), Form.sub, Form.sub', Form.sub',
    (metric d).flip (heat U n X) X,metric_self,metric_self]
  linarith only [k]

theorem drop (X : CMatrix d) : hsNorm X^2 - hsNorm (M X)^2 ≤ 2 * cost U X := by
  have k := sq_nonneg (hsNorm (X - M X))
  rw [← metric_self,Form.sub,Form.sub',Form.sub',(metric d).flip (M X) X,metric_self,metric_self] at k
  rw [← cost_dot, Form.sub',metric_self]
  linarith only [k]

#print axioms strong_drop
#print axioms displacement
end MIPStar.Connes.Thermal
