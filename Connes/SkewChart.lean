module

public import Connes.SkewLines

@[expose] public section
/-! SKEW §4. Separate the chart generators a,b from the two
measured generators x,y, as well as the translation bounds. -/
namespace MIPStar.Connes.Skew
open Crown Crown.Grid ThomGame.Analysis
noncomputable section
variable {d : ℕ} {a b x y : UnitaryMatrix d} {X : CMatrix d} {e f : ℝ}

structure Chart (e f : ℝ) (a b x y : UnitaryMatrix d) (X : CMatrix d) : Prop where
  powers : ∀ n i j k : F,
    hsNorm (act (section19 a b i j k * x ^ n.val) X -
      act (section19 a b (i + n) j (k - n*j)) X) ≤ e ∧
    hsNorm (act (section19 a b i j k * y ^ n.val) X -
      act (section19 a b i (j+n) k) X) ≤ f
  inverse_powers : ∀ n i j k : F,
    hsNorm (act (section19 a b i j k * (x ^ n.val)⁻¹) X -
      act (section19 a b (i - n) j (k + n*j)) X) ≤ e ∧
    hsNorm (act (section19 a b i j k * (y ^ n.val)⁻¹) X -
      act (section19 a b i (j-n) k) X) ≤ f

namespace Chart

variable (p : Chart e f a b x y X)
include p

/-- The first generator moves only i and the central coordinate. -/
theorem cyclic_x (i j k : F) :
    hsNorm (lift19 a b (cyclic x X) i j k - P (lift19 a b X) i j k) ≤ e := by
  rw [lift19, cyclic, act_scale, map_add, act_avg, act_avg]
  apply halfsum_sub
  · rw [← P_shift]
    apply hs_avg_sub
    intro n
    rw [← act_mul, lift19]
    exact (p.powers n i j k).1
  · rw [← P_inv]
    apply hs_avg_sub
    intro n
    rw [← act_mul, lift19]
    exact (p.inverse_powers n i j k).1

/-- The second generator shifts j. -/
theorem cyclic_y (i j k : F) :
    hsNorm (lift19 a b (cyclic y X) i j k - Q (lift19 a b X) i j k) ≤ f := by
  rw [lift19, cyclic, act_scale, map_add, act_avg, act_avg]
  apply halfsum_sub
  · rw [← Q_shift]
    apply hs_avg_sub
    intro n
    rw [← act_mul, lift19]
    exact (p.powers n i j k).2
  · rw [← Q_inv]
    apply hs_avg_sub
    intro n
    rw [← act_mul, lift19]
    exact (p.inverse_powers n i j k).2

theorem residual_x (i j k : F) :
    hsNorm (lift19 a b (loss x X) i j k -
      (lift19 a b X - P (lift19 a b X)) i j k) ≤ e := by
  have t := p.cyclic_x i j k
  simp only [lift19, loss, map_sub, Pi.sub_apply, sub_sub_sub_cancel_left] at t ⊢
  rwa [hsNorm_sub_comm]

theorem residual_y (i j k : F) :
    hsNorm (lift19 a b (loss y X) i j k -
      (lift19 a b X - Q (lift19 a b X)) i j k) ≤ f := by
  have t := p.cyclic_y i j k
  simp only [lift19, loss, map_sub, Pi.sub_apply, sub_sub_sub_cancel_left] at t ⊢
  rwa [hsNorm_sub_comm]

theorem both (i j k : F) :
    hsNorm (lift19 a b (loss x X + loss y X) i j k -
      ((lift19 a b X - P (lift19 a b X)) + (lift19 a b X - Q (lift19 a b X))) i j k)
      ≤ e+f := by
  have ax := p.residual_x i j k
  have byy := p.residual_y i j k
  have t := hsNorm_add_le
    (lift19 a b (loss x X) i j k - (lift19 a b X - P (lift19 a b X)) i j k)
    (lift19 a b (loss y X) i j k - (lift19 a b X - Q (lift19 a b X)) i j k)
  have z := t.trans (add_le_add ax byy)
  rw [sub_add_sub_comm] at z
  simp only [lift19, map_add, Pi.add_apply] at z ⊢
  exact z.trans_eq (by ring)

#print axioms both
end Chart
end
end MIPStar.Connes.Skew
