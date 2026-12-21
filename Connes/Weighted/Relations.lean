import Connes.Weighted.Measured

/-! Weighted group rewrites for the order-three rotations and the
centralities of opposite generator pairs. -/

namespace MIPStar.Connes.Weighted

open Crown ConnesSeven AltPort

variable {d : ℕ} {D : CMatrix d} {x y z : UnitaryMatrix d} {α β : ℝ}

theorem cycle_fwd (h : Measured D α (x^3) 1) (hy : disp y D ≤ β) :
    Measured D (6*α + 3*β + 2*disp x D) (ad x (ad x y)) (ad x⁻¹ y) := by
  have m := (h.act (Measured.refl hy)).conj x⁻¹
  rw [show ad (1 : UnitaryMatrix d) y = y by simp [ad], disp_inv,
    show ad (x^3) y = ad x (ad x (ad x y)) by
      simp only [ad, pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc], ad_cancel'] at m
  exact m

theorem cycle_rev (h : Measured D α (x^3) 1) (hy : disp y D ≤ β) :
    Measured D (6*(3*α) + 3*β + 2*disp x D) (ad x⁻¹ (ad x⁻¹ y)) (ad x y) := by
  have m := h.inv
  rw [← inv_pow, inv_one] at m
  simpa only [inv_inv, disp_inv] using cycle_fwd m hy

theorem ad_disp (x y : UnitaryMatrix d) (D : CMatrix d) :
    disp (ad x y) D ≤ 2*disp x D + disp y D := by
  unfold ad
  apply (disp_mul _ _ _).trans
  rw [disp_inv]
  linarith only [disp_mul x y D]

end MIPStar.Connes.Weighted
