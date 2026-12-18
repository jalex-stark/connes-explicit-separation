module

public import Connes.HeatDefect

@[expose] public section
/-! HEAT §1. A squared defect after twice the number of lazy steps
is the exact decrease of the Hilbert–Schmidt square at half time. -/
namespace MIPStar.Connes.Heat
open ThomGame.Analysis Crown Thermal
open Accel (Global)
variable {d h n : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d} {q : ℝ}
local notation "M" => matrixLazyMarkov U

theorem twice (U : Fin h → UnitaryMatrix d) (j : ℕ) (X : CMatrix d) :
    length U (j+j) X ^ 2 = hsNorm X ^ 2 - hsNorm (heat U j X) ^ 2 := by
  have h : heat U (j+j) X = heat U j (heat U j X) := by
    rw [heat,pow_add,Module.End.mul_apply]
  rw [length_sq,Form.sub,h,heat_adj,metric_self,metric_self]

theorem cap (g : Global U q) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) (j : ℕ) :
    hsNorm X^2 - hsNorm (heat U j X)^2 ≤ 202*cost U X + 400*j*q^2 := by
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

theorem short (hn : n = 2^14) (g : Global U q) (hq : 0 ≤ q)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    length U n X ≤ 15*Real.sqrt (cost U X) + 2048*q := by
  apply (sq_le_sq₀ (length_pos _ _ _) (by positivity)).mp
  rw [hn,show (2:ℕ)^14 = 8192+8192 by decide,twice]
  have a := cap g X hx 8192
  rw [Nat.cast_ofNat] at a
  linarith only [a,Real.sq_sqrt (cost_pos U X),cost_pos U X,sq_nonneg q,
    mul_nonneg (Real.sqrt_nonneg (cost U X)) hq]

theorem rate (g : Global U q) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    cost U (M X) - 200*q^2 ≤ (199/201)*(cost U X - 200*q^2) := by
  have a := g _ hx
  have b := g _ ((matrixLazyMarkov_matrixOpNorm_le U X).trans hx)
  unfold Accel.Gap at a b
  linarith only [a,b,strong_drop U X]

theorem total (g : Global U q) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) (j : ℕ) :
    cost U (heat U j X) - 200*q^2 ≤ (199/201)^j * (cost U X - 200*q^2) := by
  induction j with
  | zero => rw [heat,pow_zero,Module.End.one_apply,pow_zero,one_mul]
  | succ j ih =>
    have t := rate g _ (heat_op U j hx)
    rw [show heat U (j+1) X = M (heat U j X) by rw [heat,pow_succ',Module.End.mul_apply],
      pow_succ' (199/201:ℝ),mul_assoc]
    exact t.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

#print axioms short
#print axioms total
end MIPStar.Connes.Heat
