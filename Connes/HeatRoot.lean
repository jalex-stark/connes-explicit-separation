module

public import Connes.HeatPath

@[expose] public section
/-! HEAT §1. A shorter path works at the new matching precisions. -/
namespace MIPStar.Connes.Heat
open ThomGame.Analysis Crown
open Accel (Global)
variable {d h n r : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}

theorem decay (hn : n = 2^14) : (199/201:ℝ)^n ≤ tiny 216 := by
  have e : Real.exp (-(3/4)) ≤ 1/2 := by
    have t : (9/8:ℝ) ≤ Real.exp (1/8) := by
      linarith only [Real.add_one_le_exp (1/8)]
    have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/8) t 6
    rw [← Real.exp_nat_mul,show ((6:ℕ):ℝ)*(1/8) = 3/4 by norm_num] at v
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ((by norm_num : (2:ℝ) ≤ (9/8)^6).trans v)
  have hb : (199/201:ℝ) ≤ Real.exp (-(2/201)) := by
    linarith only [Real.add_one_le_exp (-(2/201:ℝ))]
  apply (pow_le_pow_left₀ (by norm_num) hb n).trans
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le e 216)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp,hn]
  norm_num

theorem root (hn : n = 2^14) (g : Global U (tiny r)) (hr : r ≤ 108)
    {X : CMatrix d} (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (cost U (heat U n X)) ≤ 15*tiny r := by
  have m : cost U X ≤ 1 := by
    rw [cost_egy]
    exact (matrixCoordinateEnergy_le_hsNorm_sq U X).trans
      ((pow_le_pow_left₀ (hsNorm_nonneg _) ((hsNorm_le_matrixOpNorm X).trans hx) 2).trans_eq
        (one_pow _))
  have e : (199/201:ℝ)^n ≤ (tiny r)^2 := by
    rw [tiny_pow]
    exact (decay hn).trans (tiny_anti (by omega))
  have a := mul_le_of_le_one_right (show (0:ℝ) ≤ (199/201)^n by positivity)
    (show cost U X - 200*tiny r^2 ≤ 1 by linarith only [m,sq_nonneg (tiny r)])
  apply Real.sqrt_le_iff.mpr
  exact ⟨mul_nonneg (by norm_num) (tiny_pos _).le,by
    linarith only [total g X hx n,a,e,sq_nonneg (tiny r)]⟩

#print axioms decay
#print axioms root
end MIPStar.Connes.Heat
