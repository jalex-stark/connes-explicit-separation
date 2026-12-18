module

public import Connes.FiveSharp.Lines

@[expose] public section
/-!
# Translation bounds on a single test matrix

The residual estimates below adapt CrownAverage's proof. The hypotheses now
refer only to finitely many displacements of the specified X. This permits
an independent use on weighted test matrices.
-/

namespace MIPStar.Connes.FiveSharp

open Crown Crown.Grid ThomGame.Analysis
noncomputable section

variable {d : ℕ} {x y : UnitaryMatrix d} {X : CMatrix d} {e δ : ℝ}

structure Shift (e : ℝ) (x y : UnitaryMatrix d) (X : CMatrix d) : Prop where
  powers : ∀ n i j k : F,
    hsNorm (act (section19 x y i j k * x ^ n.val) X -
      act (section19 x y (i + n) j (k - n*j)) X) ≤ e ∧
    hsNorm (act (section19 x y i j k * y ^ n.val) X -
      act (section19 x y i (j+n) k) X) ≤ e
  inverse_powers : ∀ n i j k : F,
    hsNorm (act (section19 x y i j k * (x ^ n.val)⁻¹) X -
      act (section19 x y (i - n) j (k + n*j)) X) ≤ e ∧
    hsNorm (act (section19 x y i j k * (y ^ n.val)⁻¹) X -
      act (section19 x y i (j-n) k) X) ≤ e

theorem shift_of_local (p : Local δ x y) (h : matrixOpNorm X ≤ 1) :
    Shift (40960 * δ) x y X where
  powers n i j k :=
    ⟨((p.powers n i j k).1.action h).trans_eq (by ring),
      ((p.powers n i j k).2.action h).trans_eq (by ring)⟩
  inverse_powers n i j k :=
    ⟨((p.inverse_powers n i j k).1.action h).trans_eq (by ring),
      ((p.inverse_powers n i j k).2.action h).trans_eq (by ring)⟩

namespace Shift

variable (p : Shift e x y X)
include p

/-- The first generator moves only i and the central coordinate. -/
theorem cyclic_x (i j k : F) :
    hsNorm (lift19 x y (cyclic x X) i j k - P (lift19 x y X) i j k) ≤ e := by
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
    hsNorm (lift19 x y (cyclic y X) i j k - Q (lift19 x y X) i j k) ≤ e := by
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
    hsNorm (lift19 x y (loss x X) i j k -
      (lift19 x y X - P (lift19 x y X)) i j k) ≤ e := by
  have t := p.cyclic_x i j k
  simp only [lift19, loss, map_sub, Pi.sub_apply, sub_sub_sub_cancel_left] at t ⊢
  rwa [hsNorm_sub_comm]

theorem residual_y (i j k : F) :
    hsNorm (lift19 x y (loss y X) i j k -
      (lift19 x y X - Q (lift19 x y X)) i j k) ≤ e := by
  have t := p.cyclic_y i j k
  simp only [lift19, loss, map_sub, Pi.sub_apply, sub_sub_sub_cancel_left] at t ⊢
  rwa [hsNorm_sub_comm]

theorem both (i j k : F) :
    hsNorm (lift19 x y (loss x X + loss y X) i j k -
      ((lift19 x y X - P (lift19 x y X)) + (lift19 x y X - Q (lift19 x y X))) i j k)
      ≤ 2 * e := by
  have a := p.residual_x i j k
  have b := p.residual_y i j k
  have t := hsNorm_add_le
    (lift19 x y (loss x X) i j k - (lift19 x y X - P (lift19 x y X)) i j k)
    (lift19 x y (loss y X) i j k - (lift19 x y X - Q (lift19 x y X)) i j k)
  have z := t.trans (add_le_add a b)
  rw [sub_add_sub_comm] at z
  simp only [lift19, map_add, Pi.add_apply] at z ⊢
  exact z.trans_eq (by ring)

end Shift
end
end MIPStar.Connes.FiveSharp
