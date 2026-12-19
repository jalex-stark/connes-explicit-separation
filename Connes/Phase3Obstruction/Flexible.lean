import Connes.Phase3Obstruction.Flex

/-!
Adapt SkewMeasure and SkewChart. Each comparison has a power-dependent
price. Only the first moment enters the residual vector estimates.
-/
namespace MIPStar.Connes.Phase3Obstruction
open Crown Crown.Grid ConnesSeven AltPort Residue
noncomputable section
set_option maxHeartbeats 1200000
variable {d : ℕ} {a b x y : UnitaryMatrix d} {X : CMatrix d} {δ : ℝ}

structure Flexible (δ : ℝ) (a b x y : UnitaryMatrix d) (X : CMatrix d) : Prop where
  powers : ∀ n i j k : F,
    hsNorm (act (section19 a b i j k * x ^ n.val) X -
      act (section19 a b (i + n) j (k - n*j)) X) ≤ feeX n*δ ∧
    hsNorm (act (section19 a b i j k * y ^ n.val) X -
      act (section19 a b i (j+n) k) X) ≤ feeY n*δ
  inverse_powers : ∀ n i j k : F,
    hsNorm (act (section19 a b i j k * (x ^ n.val)⁻¹) X -
      act (section19 a b (i - n) j (k + n*j)) X) ≤ feeX n*δ ∧
    hsNorm (act (section19 a b i j k * (y ^ n.val)⁻¹) X -
      act (section19 a b i (j-n) k) X) ≤ feeY n*δ

theorem meanCost {c : F → ℝ} {r : ℝ} (hc : avg c ≤ r) (hd : 0 ≤ δ)
    {f g : F → CMatrix d} (h : ∀ n, hsNorm (f n - g n) ≤ c n * δ) :
    hsNorm (avg f - avg g) ≤ r * δ := by
  rw [← avg_sub]
  apply (hs_avg _).trans
  apply (avg_mono h).trans
  simp only [mul_comm _ δ,avg_mul]
  exact mul_le_mul_of_nonneg_left hc hd

theorem chartMean (p : Clean δ a b) (u : Near (2*δ) x a) (v : Near (2*δ) y b)
    (hx : matrixOpNorm X ≤ 1) :
    Flexible δ a b x y X where
  powers n i j k :=
    ⟨((flexWalk p u v n i j k).1.action hx).trans_eq (by ring),
      ((flexWalk p u v n i j k).2.action hx).trans_eq (by ring)⟩
  inverse_powers n i j k := by
    have l := (flexWalk p u v n (i-n) j (k+n*j)).1.symm.right (x^n.val)⁻¹
    have r := (flexWalk p u v n i (j-n) k).2.symm.right (y^n.val)⁻¹
    rw [sub_add_cancel, add_sub_cancel_right, mul_inv_cancel_right] at l
    rw [sub_add_cancel, mul_inv_cancel_right] at r
    exact ⟨(l.action hx).trans_eq (by ring),(r.action hx).trans_eq (by ring)⟩

namespace Flexible

variable (hd : 0 ≤ δ) (p : Flexible δ a b x y X)
include hd p

/-- The first generator moves only i and the central coordinate. -/
theorem cyclic_x (i j k : F) :
    hsNorm (lift19 a b (cyclic x X) i j k - P (lift19 a b X) i j k) ≤ 1408*δ := by
  rw [lift19, cyclic, act_scale, map_add, act_avg, act_avg]
  apply halfsum_sub
  · rw [← P_shift]
    apply meanCost fees.1 hd
    intro n
    rw [← act_mul, lift19]
    exact (p.powers n i j k).1
  · rw [← P_inv]
    apply meanCost fees.1 hd
    intro n
    rw [← act_mul, lift19]
    exact (p.inverse_powers n i j k).1

/-- The second generator shifts j. -/
theorem cyclic_y (i j k : F) :
    hsNorm (lift19 a b (cyclic y X) i j k - Q (lift19 a b X) i j k) ≤ 425*δ := by
  rw [lift19, cyclic, act_scale, map_add, act_avg, act_avg]
  apply halfsum_sub
  · rw [← Q_shift]
    apply meanCost fees.2.1 hd
    intro n
    rw [← act_mul, lift19]
    exact (p.powers n i j k).2
  · rw [← Q_inv]
    apply meanCost fees.2.1 hd
    intro n
    rw [← act_mul, lift19]
    exact (p.inverse_powers n i j k).2

theorem residual_x (i j k : F) :
    hsNorm (lift19 a b (loss x X) i j k -
      (lift19 a b X - P (lift19 a b X)) i j k) ≤ 1408*δ := by
  have t := p.cyclic_x hd i j k
  simp only [lift19, loss, map_sub, Pi.sub_apply, sub_sub_sub_cancel_left] at t ⊢
  rwa [hsNorm_sub_comm]

theorem residual_y (i j k : F) :
    hsNorm (lift19 a b (loss y X) i j k -
      (lift19 a b X - Q (lift19 a b X)) i j k) ≤ 425*δ := by
  have t := p.cyclic_y hd i j k
  simp only [lift19, loss, map_sub, Pi.sub_apply, sub_sub_sub_cancel_left] at t ⊢
  rwa [hsNorm_sub_comm]

theorem both (i j k : F) :
    hsNorm (lift19 a b (loss x X + loss y X) i j k -
      ((lift19 a b X - P (lift19 a b X)) + (lift19 a b X - Q (lift19 a b X))) i j k)
      ≤ 1408*δ+425*δ := by
  have ax := p.residual_x hd i j k
  have byy := p.residual_y hd i j k
  have t := hsNorm_add_le
    (lift19 a b (loss x X) i j k - (lift19 a b X - P (lift19 a b X)) i j k)
    (lift19 a b (loss y X) i j k - (lift19 a b X - Q (lift19 a b X)) i j k)
  have z := t.trans (add_le_add ax byy)
  rw [sub_add_sub_comm] at z
  simp only [lift19, map_add, Pi.add_apply] at z ⊢
  exact z.trans_eq (by ring)

#print axioms both
end Flexible
end
end MIPStar.Connes.Phase3Obstruction
