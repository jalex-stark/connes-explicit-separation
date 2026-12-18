module

public import Connes.Accel.GridMean

@[expose] public section
/-! Vary the shift allowances with all four positions. This follows
FiveSharp.Shift, replacing the pointwise maximum by a quadratic mean. -/
namespace MIPStar.Connes.Accel
open Crown Crown.Grid ThomGame.Analysis FiveSharp
noncomputable section

variable {d : ℕ} {x y : UnitaryMatrix d} {X : CMatrix d} {v : F → F → F → F → ℝ}

structure MeanShift (v : F → F → F → F → ℝ) (x y : UnitaryMatrix d) (X : CMatrix d) : Prop where
  pos : ∀ i j k n, 0 ≤ v i j k n
  powers : ∀ n i j k : F,
    hsNorm (act (section19 x y i j k * x ^ n.val) X -
      act (section19 x y (i + n) j (k - n*j)) X) ≤ Real.sqrt (v i j k n) ∧
    hsNorm (act (section19 x y i j k * y ^ n.val) X -
      act (section19 x y i (j+n) k) X) ≤ Real.sqrt (v i j k n)
  inverse_powers : ∀ n i j k : F,
    hsNorm (act (section19 x y i j k * (x ^ n.val)⁻¹) X -
      act (section19 x y (i - n) j (k + n*j)) X) ≤ Real.sqrt (v i j k n) ∧
    hsNorm (act (section19 x y i j k * (y ^ n.val)⁻¹) X -
      act (section19 x y i (j-n) k) X) ≤ Real.sqrt (v i j k n)

def rows (v : F → F → F → F → ℝ) (i j k : F) := avg (v i j k)

namespace MeanShift
variable (p : MeanShift v x y X)
include p

theorem row_pos (i j k : F) : 0 ≤ rows v i j k := mean_pos (p.pos i j k)

/-- The first generator moves only i and the central coordinate. -/
theorem cyclic_x (i j k : F) :
    hsNorm (lift19 x y (cyclic x X) i j k - P (lift19 x y X) i j k) ≤ Real.sqrt (rows v i j k) := by
  rw [lift19, cyclic, act_scale, map_add, act_avg, act_avg]
  apply halfsum_sub
  · rw [← P_shift]
    apply hs_mean_root (p.pos i j k)
    intro n
    rw [← act_mul, lift19]
    exact (p.powers n i j k).1
  · rw [← P_inv]
    apply hs_mean_root (p.pos i j k)
    intro n
    rw [← act_mul, lift19]
    exact (p.inverse_powers n i j k).1

/-- The second generator shifts j. -/
theorem cyclic_y (i j k : F) :
    hsNorm (lift19 x y (cyclic y X) i j k - Q (lift19 x y X) i j k) ≤ Real.sqrt (rows v i j k) := by
  rw [lift19, cyclic, act_scale, map_add, act_avg, act_avg]
  apply halfsum_sub
  · rw [← Q_shift]
    apply hs_mean_root (p.pos i j k)
    intro n
    rw [← act_mul, lift19]
    exact (p.powers n i j k).2
  · rw [← Q_inv]
    apply hs_mean_root (p.pos i j k)
    intro n
    rw [← act_mul, lift19]
    exact (p.inverse_powers n i j k).2

theorem residual_x (i j k : F) :
    hsNorm (lift19 x y (loss x X) i j k -
      (lift19 x y X - P (lift19 x y X)) i j k) ≤ Real.sqrt (rows v i j k) := by
  have t := p.cyclic_x i j k
  simp only [lift19, loss, map_sub, Pi.sub_apply, sub_sub_sub_cancel_left] at t ⊢
  rwa [hsNorm_sub_comm]

theorem residual_y (i j k : F) :
    hsNorm (lift19 x y (loss y X) i j k -
      (lift19 x y X - Q (lift19 x y X)) i j k) ≤ Real.sqrt (rows v i j k) := by
  have t := p.cyclic_y i j k
  simp only [lift19, loss, map_sub, Pi.sub_apply, sub_sub_sub_cancel_left] at t ⊢
  rwa [hsNorm_sub_comm]

theorem both (i j k : F) :
    hsNorm (lift19 x y (loss x X + loss y X) i j k -
      ((lift19 x y X - P (lift19 x y X)) + (lift19 x y X - Q (lift19 x y X))) i j k)
      ≤ 2 * Real.sqrt (rows v i j k) := by
  have a := p.residual_x i j k
  have b := p.residual_y i j k
  have t := hsNorm_add_le
    (lift19 x y (loss x X) i j k - (lift19 x y X - P (lift19 x y X)) i j k)
    (lift19 x y (loss y X) i j k - (lift19 x y X - Q (lift19 x y X)) i j k)
  have z := t.trans (add_le_add a b)
  rw [sub_add_sub_comm] at z
  simp only [lift19, map_add, Pi.add_apply] at z ⊢
  exact z.trans_eq (by ring)

#print axioms both
end MeanShift
end
end MIPStar.Connes.Accel
