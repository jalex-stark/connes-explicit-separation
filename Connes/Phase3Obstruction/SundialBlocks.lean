import Connes.Phase3Obstruction.SundialGap

/-! Use blocks of 112 heat steps. Each block gives at least three bits
of decay for the shear energy and seven bits for the lamp energy. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open AltPort Crown Heat Thermal Weighted
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

def ticks (k : ℕ) := 112*k

theorem shear_decay (k : ℕ) :
    (105/107:ℝ)^(ticks k) ≤ 1/2^(3*k) := by
  rw [ticks,pow_mul,pow_mul,one_div,← inv_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem lamp_decay (k : ℕ) :
    (41/43:ℝ)^(ticks k) ≤ 1/2^(7*k) := by
  rw [ticks,pow_mul,pow_mul,one_div,← inv_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

variable {d h k u : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d} {q : ℝ}
    {X : CMatrix d}

theorem cooled (g : Flint.Shift U q) (hx : matrixOpNorm X ≤ 1)
    (he : cost U X ≤ (23:ℝ)*u^2*q^2) (hn : 23*u^2 ≤ 19*2^(3*k)) :
    cost U (heat U (ticks k) X) ≤ 125*q^2 := by
  have d : (1:ℝ)/2^(3*k)*(23*(u:ℝ)^2) ≤ 19 := by
    rw [one_div,inv_mul_le_iff₀ (by positivity),mul_comm _ (19:ℝ)]
    exact_mod_cast hn
  have a := mul_le_mul (shear_decay k) he (cost_pos U X) (by positivity)
  linarith only [Flint.cumulative g X hx (ticks k),a,mul_le_mul_of_nonneg_right d (sq_nonneg q),
    show 0 ≤ (105/107:ℝ)^(ticks k)*q^2 by positivity]

theorem settled (g : Steep.Bound U (5/16*q)) (hx : matrixOpNorm X ≤ 1)
    (he : cost U X ≤ (200000000:ℝ)*(u^2+1)*q^2) (hn : 2000000000*(u^2+1) ≤ 2^(7*k)*9/10) :
    cost U (heat U (ticks k) X) ≤ 43*(5/16*q)^2 := by
  have d : (1:ℝ)/2^(7*k)*(200000000*((u:ℝ)^2+1)) ≤ 9/100 := by
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    have l : (2000000000:ℝ)*(u^2+1)*10 ≤ 2^(7*k)*9 := by
      exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mp hn
    linarith only [l]
  have a := mul_le_mul (lamp_decay k) he (cost_pos U X) (by positivity)
  linarith only [Steep.total g X hx (ticks k),a,mul_le_mul_of_nonneg_right d (sq_nonneg q),
    sq_nonneg q,show 0 ≤ (41/43:ℝ)^(ticks k)*q^2 by positivity]

#print axioms cooled
#print axioms settled
end MIPStar.Connes.Phase3Obstruction.Sundial
