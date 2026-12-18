module

public import Connes.CrownHS

@[expose] public section
/-! FINITE2 §2. Use the average of the nineteen nonnegative powers and of their
adjoints. The two orientations are exact translations on the finite grid. -/
namespace MIPStar.Connes.Crown

open Grid ThomGame.Analysis
noncomputable section
variable {d : ℕ} {x y : UnitaryMatrix d} {δ : ℝ}

/-- Symmetrized cyclic mean. It is self-adjoint even without an exact order law. -/
def cyclic (x : UnitaryMatrix d) (X : CMatrix d) :=
  (1/2 : ℝ) • (avg (fun n => act (x^n.val) X) + avg (fun n => act (x^n.val)⁻¹ X))

/-- Cyclic Laplacian. -/
def loss (x : UnitaryMatrix d) (X : CMatrix d) := X - cyclic x X

/-- Isometry into the space of arrays. -/
def lift19 (x y : UnitaryMatrix d) (X : CMatrix d) (i j k : F) := act (section19 x y i j k) X

theorem hs_minus (X Y : CMatrix d) : hsNorm (X-Y) ≤ hsNorm X + hsNorm Y := by
  simpa only [sub_eq_add_neg, hsNorm_neg] using hsNorm_add_le X (-Y)

theorem halfsum {A B : CMatrix d} {r : ℝ} (a : hsNorm A ≤ r) (b : hsNorm B ≤ r) :
    hsNorm ((1/2 : ℝ) • (A+B)) ≤ r := by
  rw [hs_scale, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  linarith [hsNorm_add_le A B]

theorem halfsum_sub {A B C : CMatrix d} {r : ℝ}
    (a : hsNorm (A-C) ≤ r) (b : hsNorm (B-C) ≤ r) :
    hsNorm ((1/2 : ℝ) • (A+B) - C) ≤ r := by
  rw [show (1/2 : ℝ) • (A+B) - C = (1/2 : ℝ) • (A-C+(B-C)) by module]
  exact halfsum a b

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

#print axioms Grid.Local.both

end
end MIPStar.Connes.Crown
