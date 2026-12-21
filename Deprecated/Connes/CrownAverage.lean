import Connes.CrownAverage
import Deprecated.Connes.CrownInputs
import Deprecated.Connes.CrownGrid

/-! Declarations formerly in `Connes.CrownAverage` that no main theorem uses. -/

/-! FINITE2 §2. Use the average of the nineteen nonnegative powers and of their
adjoints. The two orientations are exact translations on the finite grid. -/
namespace MIPStar.Connes.Crown

open Grid AltPort
noncomputable section
variable {d : ℕ} {x y : UnitaryMatrix d} {δ : ℝ}

theorem loss_norm (x : UnitaryMatrix d) {X : CMatrix d} (h : hsNorm X ≤ 1) :
    hsNorm (loss x X) ≤ 2 := by
  refine (hs_minus _ _).trans ?_
  have u (z : UnitaryMatrix d) : hsNorm (act z X) ≤ 1 := (act_norm _ _).le.trans h
  have t : hsNorm (cyclic x X) ≤ 1 :=
    halfsum (hs_avg_le fun _ => u _) (hs_avg_le fun _ => u _)
  linarith

namespace Grid.Local

variable (p : Local δ x y)
include p

/-- The first generator moves only i and the central coordinate. -/
theorem cyclic_x {X : CMatrix d} (h : matrixOpNorm X ≤ 1) (i j k : F) :
    hsNorm (lift19 x y (cyclic x X) i j k - P (lift19 x y X) i j k) ≤ 40960*δ := by
  rw [lift19, cyclic, act_scale, map_add, act_avg, act_avg]
  apply halfsum_sub
  · rw [← P_shift]
    apply hs_avg_sub
    intro n
    rw [← act_mul, lift19]
    exact ((p.powers n i j k).1.action h).trans_eq (by ring)
  · rw [← P_inv]
    apply hs_avg_sub
    intro n
    rw [← act_mul, lift19]
    exact ((p.inverse_powers n i j k).1.action h).trans_eq (by ring)

/-- The second generator shifts j. -/
theorem cyclic_y {X : CMatrix d} (h : matrixOpNorm X ≤ 1) (i j k : F) :
    hsNorm (lift19 x y (cyclic y X) i j k - Q (lift19 x y X) i j k) ≤ 40960*δ := by
  rw [lift19, cyclic, act_scale, map_add, act_avg, act_avg]
  apply halfsum_sub
  · rw [← Q_shift]
    apply hs_avg_sub
    intro n
    rw [← act_mul, lift19]
    exact ((p.powers n i j k).2.action h).trans_eq (by ring)
  · rw [← Q_inv]
    apply hs_avg_sub
    intro n
    rw [← act_mul, lift19]
    exact ((p.inverse_powers n i j k).2.action h).trans_eq (by ring)

theorem residual_x {X : CMatrix d} (h : matrixOpNorm X ≤ 1) (i j k : F) :
    hsNorm (lift19 x y (loss x X) i j k -
      (lift19 x y X - P (lift19 x y X)) i j k) ≤ 40960*δ := by
  have t := p.cyclic_x h i j k
  simp only [lift19, loss, map_sub, Pi.sub_apply, sub_sub_sub_cancel_left] at t ⊢
  rwa [hsNorm_sub_comm]

theorem residual_y {X : CMatrix d} (h : matrixOpNorm X ≤ 1) (i j k : F) :
    hsNorm (lift19 x y (loss y X) i j k -
      (lift19 x y X - Q (lift19 x y X)) i j k) ≤ 40960*δ := by
  have t := p.cyclic_y h i j k
  simp only [lift19, loss, map_sub, Pi.sub_apply, sub_sub_sub_cancel_left] at t ⊢
  rwa [hsNorm_sub_comm]

theorem both {X : CMatrix d} (h : matrixOpNorm X ≤ 1) (i j k : F) :
    hsNorm (lift19 x y (loss x X + loss y X) i j k -
      ((lift19 x y X - P (lift19 x y X)) + (lift19 x y X - Q (lift19 x y X))) i j k)
      ≤ 81920*δ := by
  have a := p.residual_x h i j k
  have b := p.residual_y h i j k
  have t := hsNorm_add_le
    (lift19 x y (loss x X) i j k - (lift19 x y X - P (lift19 x y X)) i j k)
    (lift19 x y (loss y X) i j k - (lift19 x y X - Q (lift19 x y X)) i j k)
  have z := t.trans (add_le_add a b)
  rw [sub_add_sub_comm] at z
  simp only [lift19, map_add, Pi.add_apply] at z ⊢
  exact z.trans_eq (by ring)

end Grid.Local

end
end MIPStar.Connes.Crown
