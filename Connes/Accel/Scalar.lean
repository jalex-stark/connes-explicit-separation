module

public import Connes.CrownRelative
public import Connes.CrownTuned

@[expose] public section
/-! Scalar consequences of the weak gap with coefficient 1/200.
The same step estimate controls both distance and the integral of
energy roots along the heat path. -/
namespace MIPStar.Connes.Accel

variable {b c d q : ℝ}

theorem scalar (hc : 0 ≤ c) (hd : 0 ≤ d) (hq : 0 ≤ q)
    (drop : c ≤ b - d^2) (gap : b/200 ≤ d^2 + q^2) :
    d ≤ 30 * (Real.sqrt b - Real.sqrt c) + q ∧
      Real.sqrt b ≤ 450 * (Real.sqrt b - Real.sqrt c) + 30*q := by
  have cb := drop.trans (sub_le_self _ (sq_nonneg d))
  have hb := hc.trans cb
  have t := Real.sqrt_le_sqrt cb
  have upper : Real.sqrt b ≤ 15 * (d + q) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    linarith only [gap,mul_nonneg hd hq,sq_nonneg d,sq_nonneg q]
  have price : d^2 ≤ 30 * (Real.sqrt b - Real.sqrt c) * (d + q) := by
    have a := mul_le_mul_of_nonneg_left (add_le_add upper (t.trans upper))
      (sub_nonneg.mpr t)
    linarith only [a, drop, Real.sq_sqrt hb,Real.sq_sqrt hc]
  have v : d ≤ 30 * (Real.sqrt b - Real.sqrt c) + q := by
    rcases (add_nonneg hd hq).eq_or_lt with z | p
    · linarith only [hd,hq,z,t]
    apply sub_le_iff_le_add.mp
    exact le_of_mul_le_mul_right (by linarith only [price,sq_nonneg q]) p
  exact ⟨v,by linarith only [v,upper]⟩

theorem decay (n : ℕ) (hn : n = 2^21) :
    (1 - (1/200:ℝ))^n ≤ Crown.tiny 10840 := by
  have e : Real.exp (-(3/4)) ≤ 1/2 := by
    have t : (9/8:ℝ) ≤ Real.exp (1/8) := by
      linarith only [Real.add_one_le_exp (1/8)]
    have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/8) t 6
    rw [← Real.exp_nat_mul, show ((6:ℕ):ℝ)*(1/8) = 3/4 by norm_num] at v
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ((by norm_num : (2:ℝ) ≤ (9/8)^6).trans v)
  have hb : (1:ℝ) - 1/200 ≤ Real.exp (-(1/200)) := by
    linarith only [Real.add_one_le_exp (-(1/200:ℝ))]
  apply (pow_le_pow_left₀ (by norm_num) hb _).trans
  apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le e 10840)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul, Real.exp_le_exp,hn]
  norm_num

#print axioms scalar
#print axioms decay
end MIPStar.Connes.Accel
