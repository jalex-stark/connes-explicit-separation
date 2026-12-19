import Connes.Phase3Obstruction.MercuryMain

/-!
For a heat power T, the square of I-T² is bounded above by
5/4 times I-T. The remainder is the sum of (I-T)(T-1/2)²
and T³(I-T). This pays for a shorter lamp channel at unchanged
precision. The decay estimate uses a direct fifteen-step block.
-/
namespace MIPStar.Connes.Phase3Obstruction.Comet
open AltPort Crown Weighted Heat Finset
open Steep (Bound)
set_option maxHeartbeats 890000
set_option maxRecDepth 12000
variable {d h n s : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}

theorem short (U : Fin h → UnitaryMatrix d) (n : ℕ) (X : CMatrix d) :
    hsNorm (X - heat U (n+n) X)^2 ≤ 5/4*length U n X^2 := by
  let Z := heat U n X
  let T := heat U n Z
  let Q := Heat.step U n
  have g := Q.pos (Z-(1/2:ℝ) • X)
  rw [Q.sub,Q.sub',Q.sub',Q.scale',Q.scale,Q.scale,Q.scale',Q.flip X Z] at g
  change 0 ≤ (metric d).dot (Z-T) Z - 1/2*(metric d).dot (Z-T) X -
      (1/2*(metric d).dot (Z-T) X - 1/2*(1/2*(metric d).dot (X-Z) X)) at g
  have a : (metric d).dot T X = hsNorm Z^2 := by
    rw [show T = heat U n Z from rfl,heat_adj]; exact metric_self _
  have b : hsNorm T^2 ≤ (metric d).dot T Z := by
    rw [Form.flip]; exact Thermal.firm_power U n Z
  rw [show heat U (n+n) X = T by rw [heat,pow_add,Module.End.mul_apply],
    ←metric_self (X-T),Form.sub,Form.sub',Form.sub',Form.flip (metric d) X T,
    metric_self,metric_self,length_sq,Form.sub,metric_self]
  change _ ≤ 5/4*(hsNorm X^2 - (metric d).dot Z X)
  simp only [Form.sub,metric_self] at g
  linarith only [a,b,g]

omit [NeZero d] [NeZero h] in
theorem decay (hn : 2280 ≤ n) : (41/43:ℝ)^n ≤ tiny 152 := by
  apply (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans
  rw [show 2280 = (15:ℕ)*152 by decide,pow_mul,tiny]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem settled (hn : 2280 ≤ n) (g : Bound U (tiny s)) (hr : s ≤ 76)
    {X : CMatrix d} (hx : matrixOpNorm X ≤ 1) :
    cost U (heat U n X) ≤ 43*tiny s^2 := by
  have m : cost U X ≤ 1 := by
    rw [cost_egy]
    exact (matrixCoordinateEnergy_le_hsNorm_sq U X).trans
      ((pow_le_pow_left₀ (hsNorm_nonneg _) ((hsNorm_le_matrixOpNorm X).trans hx) 2).trans_eq
        (one_pow _))
  have e : (41/43:ℝ)^n ≤ (tiny s)^2 := by
    rw [tiny_pow]
    exact (decay hn).trans (tiny_anti (by omega))
  have a := mul_le_of_le_one_right (show (0:ℝ) ≤ (41/43)^n by positivity)
    (show cost U X - 42*tiny s^2 ≤ 1 by linarith only [m,sq_nonneg (tiny s)])
  linarith only [Steep.total g X hx n,a,e]

#print axioms short
#print axioms settled
end MIPStar.Connes.Phase3Obstruction.Comet
